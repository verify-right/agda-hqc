// Reproduce the HQC v5.1.0 KEM known-answer tests (PQCkemKAT_*.rsp) with the
// Agda JavaScript backend for the ring products (HQC.Sparse.multiplyAt) and the
// concatenated code (HQC.Parameters: Code.encode, Code.decode).
// The harness supplies what the Agda model takes as parameters: the NIST
// AES-256-CTR DRBG, SHAKE256 and SHA3, both fixed-weight samplers and byte
// layouts, following src/common/hqc-kem.c, src/ref/hqc.c and src/ref/vector.c.
// Checked per vector: pk, sk, ct, ss, and decapsulation of ct to ss.
import assert from 'node:assert/strict';
import { createCipheriv, createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [build, reference, selection = 'all', count = '100'] = process.argv.slice(2);
if (!build || !reference || !['all', '1', '3', '5'].includes(selection) ||
    !Number.isInteger(Number(count)) || Number(count) < 1 || Number(count) > 100) {
  throw new Error('Usage: node tests/kem.mjs JS_DIR HQC_V5_1_0 [all|1|3|5] [vectors per level, 1–100]');
}
const load = async name => (await import(pathToFileURL(resolve(build, 'jAgda.' + name + '.mjs')))).default;
const [B, P, S, V, F] = await Promise.all(
  ['HQC.Byte', 'HQC.Parameters', 'HQC.Sparse', 'Data.Vec.Base', 'Data.Fin.Base'].map(load));

// Agda values.
const vector = values => values.reduceRight((v, x) => V.Vec['_∷_'](null)(x)(v), V.Vec['[]']);
const bytes = Array.from({length: 256}, (_, i) => B.byte(BigInt(i)));
const toVector = buffer => vector(Array.from(buffer, x => bytes[x]));
function fromVector(v) {
  const result = [];
  for (; v[0] !== '[]'; v = v[3]) result.push(Number(B.number(null)(v[2])));
  return Buffer.from(result);
}
const pair = (a, b) => ['_,_', a, b];
const fins = [F.Fin.zero(null)];
for (let i = 1; i < 90; i++) fins.push(F.Fin.suc(null)(fins[i - 1]));
const paths = Array.from({length: 128}, (_, x) =>
  vector(Array.from({length: 7}, (_, j) => Boolean(x & (1 << (6 - j))))));
const pathNumber = v => { let n = 0; for (; v[0] !== '[]'; v = v[3]) n = 2 * n + Number(v[2]); return n; };

// Bit vectors as Buffers, least significant bit first (the C uint64_t layout).
const bit = buf => i => Boolean(buf[Number(i) >> 3] & (1 << (Number(i) & 7)));
function evaluate(count, f) {
  const buf = Buffer.alloc(Math.ceil(count / 8));
  for (let i = 0; i < count; i++) if (f(BigInt(i))) buf[i >> 3] |= 1 << (i & 7);
  return buf;
}
const xor = (a, b) => Buffer.from(a.map((x, i) => x ^ b[i]));
const fromSupport = (n, support) => {
  const buf = Buffer.alloc(Math.ceil(n / 8));
  for (const i of support) buf[i >> 3] |= 1 << (i & 7);
  return buf;
};

// NIST AES-256-CTR DRBG (lib/nist-rng/rng.c).
function drbg(entropy) {
  let key = Buffer.alloc(32), v = Buffer.alloc(16);
  const increment = () => { for (let j = 15; j >= 0 && ++v[j] === 256; j--) v[j] = 0; };
  const block = () => { increment(); const c = createCipheriv('aes-256-ecb', key, null); c.setAutoPadding(false); return c.update(v); };
  const update = provided => {
    let temp = Buffer.concat([block(), block(), block()]);
    if (provided) temp = xor(temp, provided);
    key = temp.subarray(0, 32); v = temp.subarray(32, 48);
  };
  update(entropy);
  return length => {
    const out = [];
    for (let left = length; left > 0; left -= 16) out.push(block());
    update(null);
    return Buffer.concat(out).subarray(0, length);
  };
}

const shake = (input, length) => createHash('shake256', {outputLength: length}).update(input).digest();
const sha3 = (bits, ...parts) => parts.reduce((h, p) => h.update(p), createHash('sha3-' + bits)).digest();
// An XOF stream; SHAKE256 output is prefix-consistent, so a longer squeeze extends a shorter one.
function stream(input) {
  let buffer = Buffer.alloc(0), position = 0;
  return length => {
    while (position + length > buffer.length) buffer = shake(input, 2 * buffer.length + length + 4096);
    position += length;
    return buffer.subarray(position - length, position);
  };
}

function level(name, n, n1n2, omega, omegaR, omegaE, k, threshold, copies) {
  const code = P['HQC' + name].Code;
  const nBytes = Math.ceil(n / 8);
  // vect_generate_random_support1: 24-bit candidates, rejection, mod n, no repeats.
  const support1 = (read, weight) => {
    const support = [];
    while (support.length < weight) {
      const c = read(3).readUIntLE(0, 3);
      if (c < threshold && !support.includes(c % n)) support.push(c % n);
    }
    return support;
  };
  // vect_generate_random_support2: Lemire reduction, then Floyd's repair.
  const support2 = (read, weight) => {
    const words = read(4 * weight);
    const support = Array.from({length: weight}, (_, i) => i + Number((BigInt(words.readUInt32LE(4 * i)) * BigInt(n - i)) >> 32n));
    for (let i = weight - 2; i >= 0; i--) if (support.slice(i + 1).includes(support[i])) support[i] = i;
    return support;
  };
  const random = read => { const h = Buffer.from(read(nBytes)); if (n % 8) h[nBytes - 1] &= (1 << (n % 8)) - 1; return h; };
  const multiply = S.multiplyAt(BigInt(n - 1));
  // Agda: support · dense in F2[X]/(X^n − 1), evaluated at the first `length` coordinates.
  const product = (support, dense, length) => evaluate(length, multiply(support.map(BigInt))(bit(dense)));

  const symbols = n1n2 / 128 / copies;
  function encode(m) {
    const codeword = code.encode(toVector(m));
    const wire = Buffer.alloc(n1n2 / 8);
    for (let i = 0; i < symbols; i++) for (let j = 0; j < copies; j++) for (let x = 0; x < 128; x++)
      if (codeword(pair(fins[i], pair(fins[j], paths[x])))) wire[(i * copies + j) * 16 + (x >> 3)] |= 1 << ((x ^ 7) & 7);
    return wire;
  }
  function decode(received) {
    const view = index => {
      const i = Number(F['toℕ'](null)(index[1])), j = Number(F['toℕ'](null)(index[2][1]));
      return bit(received)((i * copies + j) * 128 + (pathNumber(index[2][2]) ^ 7));
    };
    return fromVector(code.decode(view));
  }

  function pkeKeygen(seed) {
    const pair = sha3(512, seed, Buffer.from([2]));
    const seedDk = pair.subarray(0, 32), seedEk = pair.subarray(32, 64);
    const dk = stream(seedDk);
    const y = support1(dk, omega), x = support1(dk, omega);
    const h = random(stream(seedEk));
    const s = xor(fromSupport(n, x), product(y, h, n));
    return {ek: Buffer.concat([seedEk, s]), y};
  }
  function encrypt(ek, m, theta) {
    const h = random(stream(ek.subarray(0, 32))), s = ek.subarray(32);
    const read = stream(theta);
    const r2 = support2(read, omegaR), e = support2(read, omegaE), r1 = support2(read, omegaR);
    const u = xor(fromSupport(n, r1), product(r2, h, n));
    const v = xor(encode(m), xor(product(r2, s, n1n2), fromSupport(n, e).subarray(0, n1n2 / 8)));
    return Buffer.concat([u, v]);
  }
  function keygen(seedKem) {
    const seedPke = shake(Buffer.concat([seedKem, Buffer.from([k])]), 32);
    return {pk: pkeKeygen(seedPke).ek, sk: seedKem};
  }
  function encaps(pk, m, salt) {
    const kTheta = sha3(512, sha3(256, pk, Buffer.from([1])), m, salt, Buffer.from([0]));
    return {ct: Buffer.concat([encrypt(pk, m, kTheta.subarray(32)), salt]), ss: kTheta.subarray(0, 32)};
  }
  function decaps(sk, ct) {
    const expanded = shake(Buffer.concat([sk, Buffer.from([k])]), 32 + k);
    const {ek, y} = pkeKeygen(expanded.subarray(0, 32));
    const sigma = expanded.subarray(32);
    const u = ct.subarray(0, nBytes), v = ct.subarray(nBytes, nBytes + n1n2 / 8), salt = ct.subarray(nBytes + n1n2 / 8);
    const m = decode(xor(v, product(y, u, n1n2)));
    const hashEk = sha3(256, ek, Buffer.from([1]));
    const kTheta = sha3(512, hashEk, m, salt, Buffer.from([0]));
    const same = encrypt(ek, m, kTheta.subarray(32)).equals(ct.subarray(0, nBytes + n1n2 / 8));
    return same ? kTheta.subarray(0, 32) : sha3(256, hashEk, sigma, u, v, salt, Buffer.from([3]));
  }
  return {k, keygen, encaps, decaps};
}

const levels = {
  1: level(1, 17669, 17664, 67, 76, 76, 16, 16767881, 3),
  3: level(3, 35851, 35840, 101, 114, 114, 24, 16742417, 5),
  5: level(5, 57637, 57600, 132, 150, 150, 32, 16772367, 5),
};

for (const name of ['1', '3', '5']) {
  if (selection !== 'all' && selection !== name) continue;
  const L = levels[name];
  const file = readFileSync(resolve(reference, 'kats', 'ref', 'hqc-' + name, 'PQCkemKAT_32.rsp'), 'utf8');
  const records = file.split(/\n(?=count = )/).slice(1, 1 + Number(count));
  assert.equal(records.length, Number(count));
  for (const record of records) {
    const field = key => Buffer.from(record.match(new RegExp('^' + key + ' = ([0-9A-F]*)$', 'm'))[1], 'hex');
    const random = drbg(field('seed'));
    const {pk, sk} = L.keygen(random(32));
    assert.deepEqual(pk, field('pk'), 'pk');
    assert.deepEqual(sk, field('sk'), 'sk');
    const {ct, ss} = L.encaps(pk, random(L.k), random(16));
    assert.deepEqual(ct, field('ct'), 'ct');
    assert.deepEqual(ss, field('ss'), 'ss');
    assert.deepEqual(L.decaps(sk, ct), ss, 'decaps');
  }
  console.log('HQC-' + name + ' passed ' + records.length + ' KEM vectors');
}
