'use strict';

const assert = require('node:assert/strict');

function residue(a, b) {
  return ((a % b) + b) % b;
}

function valuation(a, prime, precision) {
  let exponent = 0;
  let value = a;
  while (exponent < precision && value % prime === 0) {
    value /= prime;
    exponent++;
  }
  return exponent;
}

function formula(matrix, prime, level) {
  const [a, b, c, d] = matrix;
  const depth = Math.min(valuation(b, prime, level), valuation(c, prime, level),
    valuation(d - a, prime, level));
  if (depth === level) {
    return { depth, count: prime ** level + prime ** (level - 1), type: 'scalar' };
  }
  const scale = prime ** depth;
  const precision = level - depth;
  const modulus = prime ** precision;
  // Subtract aI and divide by prime^depth; the top left entry becomes zero.
  const upper = residue(b / scale, modulus);
  const lower = residue(c / scale, modulus);
  const trace = residue((d - a) / scale, modulus);
  const discriminant = residue(trace * trace + 4 * upper * lower, modulus);
  const order = valuation(discriminant, prime, precision);
  let roots = 0;
  let type;
  if (order === precision) {
    roots = prime ** Math.floor(precision / 2);
    type = 'zero discriminant';
  } else if (order % 2 !== 0) {
    type = 'odd valuation';
  } else {
    const unit = residue(discriminant / prime ** order, prime);
    let isSquare = false;
    for (let x = 1; x < prime; x++) isSquare ||= residue(x * x, prime) === unit;
    if (isSquare) roots = 2 * prime ** (order / 2);
    type = isSquare ? 'square unit' : 'nonsquare unit';
  }
  return { depth, precision, discriminant, order, count: scale * roots, type };
}

function projectiveLines(prime, level) {
  const modulus = prime ** level;
  const units = Array.from({ length: modulus }, (_, x) => x).filter((x) => x % prime !== 0);
  const lineOf = new Int32Array(modulus * modulus).fill(-1);
  const representatives = [];
  // Partition primitive vectors directly into orbits under multiplication by units.
  for (let x = 0; x < modulus; x++) {
    for (let y = 0; y < modulus; y++) {
      if (x % prime === 0 && y % prime === 0) continue;
      if (lineOf[x * modulus + y] !== -1) continue;
      const line = representatives.length;
      representatives.push([x, y]);
      for (const unit of units) {
        const key = ((unit * x) % modulus) * modulus + ((unit * y) % modulus);
        assert.equal(lineOf[key], -1, 'unit action on primitive vectors must be free');
        lineOf[key] = line;
      }
    }
  }
  return { modulus, lineOf, representatives };
}

function directCount([a, b, c, d], { modulus, lineOf, representatives }) {
  let count = 0;
  for (let i = 0; i < representatives.length; i++) {
    const [x, y] = representatives[i];
    const u = (a * x + b * y) % modulus;
    const v = (c * x + d * y) % modulus;
    const imageLine = lineOf[u * modulus + v];
    assert.notEqual(imageLine, -1, 'invertible matrix must preserve primitivity');
    if (imageLine === i) count++;
  }
  return count;
}

function exhaustive(prime, level) {
  const universe = projectiveLines(prime, level);
  const { modulus, representatives } = universe;
  assert.equal(representatives.length, modulus + modulus / prime);
  const histogram = Object.create(null);
  let matrices = 0;
  for (let a = 0; a < modulus; a++) {
    for (let b = 0; b < modulus; b++) {
      for (let c = 0; c < modulus; c++) {
        for (let d = 0; d < modulus; d++) {
          if ((a * d - b * c) % prime === 0) continue;
          const matrix = [a, b, c, d];
          const expected = formula(matrix, prime, level);
          const actual = directCount(matrix, universe);
          if (expected.count !== actual) {
            assert.fail(JSON.stringify({ prime, level, matrix, expected, actual }));
          }
          const label = `${expected.depth}/${expected.type}`;
          histogram[label] = (histogram[label] ?? 0) + 1;
          matrices++;
        }
      }
    }
  }
  return { prime, level, matrices, projectiveLines: representatives.length, histogram };
}

for (const [prime, level] of [[3, 1], [3, 2], [3, 3], [5, 1], [5, 2]]) {
  process.stdout.write(`${JSON.stringify(exhaustive(prime, level))}\n`);
}

for (const { prime, level, matrix, count } of [
  { prime: 3, level: 2, matrix: [1, 3, 0, 1], count: 3 },
  { prime: 3, level: 3, matrix: [1, 9, 3, 1], count: 0 },
  { prime: 3, level: 4, matrix: [1, 27, 3, 1], count: 18 },
  { prime: 3, level: 4, matrix: [1, 54, 3, 1], count: 0 },
  { prime: 3, level: 4, matrix: [1, 0, 3, 1], count: 9 },
]) {
  const expected = formula(matrix, prime, level);
  const actual = directCount(matrix, projectiveLines(prime, level));
  assert.equal(expected.count, count);
  assert.equal(actual, count);
  process.stdout.write(`${JSON.stringify({ prime, level, matrix, ...expected })}\n`);
}

const curvePointCounts = Array.from({ length: 7 }, (_, x) =>
  Array.from({ length: 7 }, (_, y) => y).filter((y) =>
    residue(y * y - x ** 3 - 1, 7) === 0).length);
assert.equal(1 + curvePointCounts.reduce((sum, count) => sum + count, 0), 12);

// For y^2 = x^3 + 1 over F_7, Frobenius over F_(7^3) has matrix 10I + 9C.
// The report derives the companion form C = [[0,-3],[1,0]] from the trace.
const curveFixedLines = [4, 12, 9, 0].map((count, index) => {
  const level = index + 1;
  const universe = projectiveLines(3, level);
  const matrix = [10, -27, 9, 10].map((entry) => residue(entry, universe.modulus));
  assert.equal(formula(matrix, 3, level).count, count);
  assert.equal(directCount(matrix, universe), count);
  return count;
});
process.stdout.write(`${JSON.stringify({ ok: true, curvePointCounts, curveFixedLines })}\n`);
