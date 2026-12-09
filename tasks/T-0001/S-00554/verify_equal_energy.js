'use strict';

const assert = require('node:assert/strict');

function symmetricSet(positive) {
  return positive.flatMap(x => [x, -x]);
}

function pairSumCounts(set, normalize) {
  const counts = new Map();
  for (const a of set) {
    for (const b of set) {
      const sum = normalize(a + b);
      counts.set(sum, (counts.get(sum) ?? 0) + 1);
    }
  }
  return counts;
}

function quadrupleCount(set, normalize) {
  let count = 0;
  for (const a of set) {
    for (const b of set) {
      for (const c of set) {
        for (const d of set) {
          if (normalize(a + b - c - d) === 0) count++;
        }
      }
    }
  }
  return count;
}

const templates = [
  { positive: [1, 2, 3, 7], expectedSupport: 20 },
  { positive: [1, 2, 5, 6], expectedSupport: 22 },
];

const examples = [];
for (const { positive, expectedSupport } of templates) {
  const set = symmetricSet(positive);
  assert.equal(new Set(set).size, 8);
  assert(!set.includes(0));

  const counts = pairSumCounts(set, x => x);
  const nonnegativeCounts = [...counts].filter(([sum]) => sum >= 0).sort(([a], [b]) => a - b);
  assert([...counts.keys()].every(sum => Math.abs(sum) <= 14));
  assert.equal(counts.get(0), 8);
  assert.equal(counts.size - 1, expectedSupport);
  assert.equal([...counts.values()].reduce((total, count) => total + count ** 2, 0), 248);
  assert.equal(quadrupleCount(set, x => x), 248);

  for (const modulus of [29, 30, 31, 37]) {
    const normalize = x => ((x % modulus) + modulus) % modulus;
    const residues = set.map(normalize);
    const reducedCounts = pairSumCounts(residues, normalize);
    assert.equal(new Set(residues).size, 8);
    assert.equal(reducedCounts.size - 1, expectedSupport);
    assert.equal(quadrupleCount(residues, normalize), 248);
    for (const [sum, count] of counts) assert.equal(reducedCounts.get(normalize(sum)), count);
  }

  examples.push({ positive, energy: 248, nonzeroSupport: expectedSupport, nonnegativeCounts });
}

console.log(JSON.stringify({ ok: true, examples }));
