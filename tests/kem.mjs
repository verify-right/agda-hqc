// Reproduce the HQC v5.1.0 KEM known-answer tests (kats/ref/hqc-*/PQCkemKAT_32.rsp)
// with the compiled Agda KEM `HQC.ImplementationLevels`: key generation,
// encapsulation and decapsulation, including the samplers, the code, the
// ring products and the byte layout. This file supplies only what the Agda
// model takes as parameters: SHAKE256, SHA3-256 and SHA3-512 (node:crypto),
// and the NIST AES-256-CTR DRBG that produces the seeds, messages and salts.
// Checked per vector: pk, sk, ct, ss, decapsulation of ct to ss, and
// implicit rejection: flipping a padding bit of u (outside the image of
// encryption) gives K̄ = SHA3-256(H(pk) ‖ σ ‖ ct′ ‖ 3).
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
const [I, B] = await Promise.all(['HQC.ImplementationLevels', 'HQC.Byte'].map(load));

// Agda values: Seq Byte is ["_∷_", byte, rest] / ["[]"]; Byte is Vec Bool 8.
const bytes = Array.from({length: 256}, (_, i) => B.byte(BigInt(i)));
function toSeq(buffer) {
  let s = ['[]'];
  for (let i = buffer.length - 1; i >= 0; i--) s = ['_∷_', bytes[buffer[i]], s];
  return s;
}
function fromSeq(s) {
  const out = [];
  for (; s[0] !== '[]'; s = s[2]) out.push(Number(B.number(null)(s[1])));
  return Buffer.from(out);
}

// External primitives.
const xof = seed => length => toSeq(createHash('shake256', {outputLength: Number(length)}).update(fromSeq(seed)).digest());
const sha3 = bits => input => toSeq(createHash('sha3-' + bits).update(fromSeq(input)).digest());

// NIST AES-256-CTR DRBG (lib/nist-rng/rng.c).
function drbg(entropy) {
  let key = Buffer.alloc(32), v = Buffer.alloc(16);
  const increment = () => { for (let j = 15; j >= 0 && ++v[j] === 256; j--) v[j] = 0; };
  const block = () => { increment(); const c = createCipheriv('aes-256-ecb', key, null); c.setAutoPadding(false); return c.update(v); };
  const update = provided => {
    let temp = Buffer.concat([block(), block(), block()]);
    if (provided) temp = Buffer.from(temp.map((x, i) => x ^ provided[i]));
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

for (const [name, k, n] of [['1', 16, 17669], ['3', 24, 35851], ['5', 32, 57637]]) {
  if (selection !== 'all' && selection !== name) continue;
  const L = I['HQC' + name];
  const kem = f => f(xof)(sha3(256))(sha3(512));
  const file = readFileSync(resolve(reference, 'kats', 'ref', 'hqc-' + name, 'PQCkemKAT_32.rsp'), 'utf8');
  const records = file.split(/\n(?=count = )/).slice(1, 1 + Number(count));
  assert.equal(records.length, Number(count));
  for (const record of records) {
    const field = key => Buffer.from(record.match(new RegExp('^' + key + ' = ([0-9A-F]*)$', 'm'))[1], 'hex');
    const random = drbg(field('seed'));
    const keys = kem(L.keygen)(toSeq(random(32)));
    assert.equal(keys[0], 'just', 'key generation ran out of fuel');
    const [, pk, sk] = keys[1];
    assert.deepEqual(fromSeq(pk), field('pk'), 'pk');
    assert.deepEqual(fromSeq(sk), field('sk'), 'sk');
    const [, ss, ct] = kem(L.encapsulate)(pk)(toSeq(random(k)))(toSeq(random(16)));
    assert.deepEqual(fromSeq(ct), field('ct'), 'ct');
    assert.deepEqual(fromSeq(ss), field('ss'), 'ss');
    assert.deepEqual(fromSeq(kem(L.decapsulate)(sk)(ct)), field('ss'), 'decaps');
    const forged = Buffer.from(fromSeq(ct));
    forged[Math.ceil(n / 8) - 1] ^= 0x80;
    const sigma = createHash('shake256', {outputLength: 32 + k}).update(Buffer.concat([fromSeq(sk), Buffer.from([k])])).digest().subarray(32);
    const hashPk = createHash('sha3-256').update(Buffer.concat([fromSeq(pk), Buffer.from([1])])).digest();
    const rejection = createHash('sha3-256').update(Buffer.concat([hashPk, sigma, forged, Buffer.from([3])])).digest();
    assert.deepEqual(fromSeq(kem(L.decapsulate)(sk)(toSeq(forged))), rejection, 'implicit rejection');
  }
  console.log('HQC-' + name + ' passed ' + records.length + ' KEM vectors');
}
