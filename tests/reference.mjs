// Compare the Agda JS backend with the HQC v5.1.0 reference files.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [build, reference, selection = 'all', count = '100'] = process.argv.slice(2);
if (!build || !reference || !['all', '1', '3', '5'].includes(selection) ||
    !Number.isInteger(Number(count)) || Number(count) < 1 || Number(count) > 100) {
  throw new Error('Usage: node tests/reference.mjs JS_DIR HQC_V5_1_0 [all|1|3|5] [samples per scenario, 1–100]');
}
const load = async name => (await import(pathToFileURL(resolve(build, 'jAgda.' + name + '.mjs')))).default;
const [B, RS, P, S, V, F, C] = await Promise.all(
  ['HQC.Byte', 'HQC.ReedSolomon', 'HQC.Parameters', 'HQC.Sparse', 'Data.Vec.Base', 'Data.Fin.Base', 'HQC.Concatenated'].map(load)
);
const vector = values => values.reduceRight((v, x) => V.Vec['_∷_'](null)(x)(v), V.Vec['[]']);
const bytes = Array.from({length: 256}, (_, i) => B.byte(BigInt(i)));
const toVector = buffer => vector(Array.from(buffer, x => bytes[x]));
function fromVector(v) {
  const result = [];
  while (v[0] !== '[]') {
    result.push(Number(B.number(null)(v[2])));
    v = v[3];
  }
  return Buffer.from(result);
}
const pair = (a, b) => ['_,_', a, b];
const fins = [F.Fin.zero(null)];
for (let i = 1; i < 90; i++) fins.push(F.Fin.suc(null)(fins[i - 1]));
const paths = Array.from({length: 128}, (_, x) =>
  vector(Array.from({length: 7}, (_, j) => Boolean(x & (1 << (6 - j))))));
function pathNumber(v) {
  let n = 0;
  while (v[0] !== '[]') {
    n = 2 * n + Number(v[2]);
    v = v[3];
  }
  return n;
}

const wireOffsets = paths.map(p => Number(F['toℕ'](null)(C.wireBit(p))));
assert.deepEqual(wireOffsets, paths.map((_, x) => x ^ 7));
const affineWords = bytes.map(b => {
  const raw = Buffer.alloc(16);
  const value = C.value(null)(C.symbol(b));
  for (const [i, path] of paths.entries()) {
    if (value(path)) raw[wireOffsets[i] >> 3] |= 1 << (wireOffsets[i] & 7);
  }
  return raw;
});
const bitCounts = Array.from({length: 256}, (_, n) => n.toString(2).replaceAll('0', '').length);
function checkMargins(symbols, noisy, copies) {
  let margin = Infinity, low = Infinity, high = 0;
  for (const [i, expected] of symbols.entries()) {
    const block = noisy.subarray(i * 16 * copies, (i + 1) * 16 * copies);
    const distances = affineWords.map(word =>
      block.reduce((d, v, j) => d + bitCounts[v ^ word[j % 16]], 0));
    const best = distances[expected];
    low = Math.min(low, best);
    high = Math.max(high, best);
    const rival = Math.min(...distances.filter((_, b) => b !== expected));
    margin = Math.min(margin, rival - best);
  }
  assert.ok(margin > 0, 'intended symbol must be the unique closest in every reference block');
  console.log('Trace block errors', low, 'to', high, 'minimum winning margin', margin);
}

function checkOuter(params, t, k, file) {
  const encode = RS.encode(BigInt(2 * t))(BigInt(k))(params.generator);
  let checked = 0;
  for (const scenario of file.split('# ===== BEGIN SCENARIO: ').slice(1)) {
    const records = scenario.split('# sample ').slice(1, 1 + Number(count));
    assert.equal(records.length, Number(count));
    for (const record of records) {
      const field = key => Buffer.from(record.match(new RegExp('^' + key + ' = (.+)$', 'm'))[1].replaceAll(' ', '').trim(), 'hex');
      assert.deepEqual(fromVector(encode(toVector(field('message')))), field('codeword'));
      assert.deepEqual(fromVector(params.Outer.decode(toVector(field('corrupted')))), field('decoded'));
      checked++;
    }
  }
  assert.equal(checked, 8 * Number(count));
  return checked;
}

function checkTrace(params, n, wordCount, copies, text) {
  const lines = text.split('\n');
  const field = key => Buffer.from(lines.find(s => s.startsWith(key + ': ')).slice(key.length + 2).trim(), 'hex');
  const bit = buf => i => Boolean(buf[Number(i) >> 3] & (1 << (Number(i) & 7)));
  const positions = buf => Array.from({length: n}, (_, i) => i).filter(bit(buf)).map(BigInt);
  const plus = (a, b) => i => a(i) !== b(i);
  function evaluate(count, f) {
    const buf = Buffer.alloc(Math.ceil(count / 8));
    for (let i = 0; i < count; i++) if (f(BigInt(i))) buf[i >> 3] |= 1 << (i & 7);
    return buf;
  }
  function matches(buf, key) {
    assert.deepEqual(buf, field(key), key);
    return bit(buf);
  }

  const message = field('m');
  const encoded = params.Code.encode(toVector(message));
  const bits = wordCount * copies * 128;
  const wire = Buffer.alloc(bits / 8);
  for (let i = 0; i < wordCount; i++) {
    for (let j = 0; j < copies; j++) {
      for (let x = 0; x < 128; x++) {
        if (encoded(pair(fins[i], pair(fins[j], paths[x])))) {
          wire[(i * copies + j) * 16 + (x >> 3)] |= 1 << ((x ^ 7) & 7);
        }
      }
    }
  }
  const codeword = matches(wire, 'Concatenated code word');

  const multiply = S.multiplyAt(BigInt(n - 1));
  const h = bit(field('h')), r2 = positions(field('r2')), y = positions(field('y'));
  const s = matches(evaluate(n, plus(bit(field('x')), multiply(y)(h))), 's');
  const u = matches(evaluate(n, plus(bit(field('r1')), multiply(r2)(h))), 'u');
  const mask = matches(evaluate(bits, plus(multiply(r2)(s), bit(field('e')))), 'Truncate(s.r2 + e)');
  const v = matches(evaluate(bits, plus(codeword, mask)), 'v');
  const uy = matches(evaluate(bits, multiply(y)(u)), 'Truncate(u.y)');
  const noisy = matches(evaluate(bits, plus(v, uy)), 'v - Truncate(u.y)');

  checkMargins(field('Reed-Solomon code word'), field('v - Truncate(u.y)'), copies);

  for (const received of [codeword, noisy]) {
    const view = index => {
      const i = Number(F['toℕ'](null)(index[1]));
      const j = Number(F['toℕ'](null)(index[2][1]));
      return received((i * copies + j) * 128 + (pathNumber(index[2][2]) ^ 7));
    };
    assert.deepEqual(fromVector(params.Code.decode(view)), message);
  }
}

for (const [level, t, k, n, copies] of [[1, 15, 16, 17669, 3], [3, 16, 24, 35851, 5], [5, 29, 32, 57637, 5]]) {
  if (selection !== 'all' && selection !== String(level)) continue;
  const params = P['HQC' + level];
  const file = name => readFileSync(resolve(reference, 'kats', name, 'hqc-' + level,
    name === 'rs' ? 'rs.tv' : 'intermediates_values'), 'utf8');
  checkTrace(params, n, 2 * t + k, copies, file('ref'));
  console.log('HQC-' + level + ' expanded PKE trace passed');
  const total = checkOuter(params, t, k, file('rs'));
  console.log('HQC-' + level + ' passed ' + total + ' Reed–Solomon vectors');
}
