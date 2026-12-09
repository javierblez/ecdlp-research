const assert = require('node:assert/strict');

const radix = 29;
const symmetric = (positive) => positive.flatMap((x) => [-x, x]);
const seeds = [symmetric([1, 2, 3, 7]), symmetric([1, 2, 5, 6])];
const mod = (x, r) => ((x % r) + r) % r;
const increment = (map, key, count = 1) => map.set(key, (map.get(key) ?? 0) + count);

function pairMultiplicities(points, modulus) {
  const counts = new Map();
  for (const x of points) {
    for (const y of points) increment(counts, modulus === undefined ? x + y : mod(x + y, modulus));
  }
  return counts;
}

function encodePower(points, k) {
  let encoded = [0];
  for (let i = 0; i < k; i++) {
    const place = radix ** i;
    encoded = encoded.flatMap((value) => points.map((digit) => value + place * digit));
  }
  return encoded;
}

function sumPower(seedCounts, k, modulus) {
  let encoded = new Map([[0, 1]]);
  for (let i = 0; i < k; i++) {
    const place = radix ** i;
    const next = new Map();
    for (const [prefix, oldMultiplicity] of encoded) {
      for (const [digit, digitMultiplicity] of seedCounts) {
        const sum = mod(prefix + place * digit, modulus);
        assert(!next.has(sum), 'Two different digit tuples encode the same sum');
        next.set(sum, oldMultiplicity * digitMultiplicity);
      }
    }
    encoded = next;
  }
  return encoded;
}

function histogram(counts) {
  const result = new Map();
  for (const count of counts.values()) increment(result, count);
  return result;
}

function histogramPower(seedHistogram, k) {
  let result = new Map([[1, 1]]);
  for (let i = 0; i < k; i++) {
    const next = new Map();
    for (const [a, copiesA] of result) {
      for (const [b, copiesB] of seedHistogram) increment(next, a * b, copiesA * copiesB);
    }
    result = next;
  }
  return result;
}

function stats(counts, size) {
  let energy = 0;
  let peak = 0;
  let totalPairs = 0;
  for (const count of counts.values()) {
    energy += count * count;
    peak = Math.max(peak, count);
    totalPairs += count;
  }
  assert.equal(totalPairs, size ** 2);
  return { size, support: counts.size, peak, energy };
}

// Sum m log(m) by prime coefficients, without evaluating any logarithms.
function weightedLog(hist) {
  const coefficients = new Map();
  for (const [multiplicity, frequency] of hist) {
    for (let remaining = multiplicity, p = 2; remaining > 1; p++) {
      while (remaining % p === 0) {
        increment(coefficients, p, multiplicity * frequency);
        remaining /= p;
      }
    }
  }
  return coefficients;
}

const baseCounts = seeds.map((points) => pairMultiplicities(points));
const baseHistograms = baseCounts.map(histogram);
const histogramDelta = new Map();
for (const m of new Set(baseHistograms.flatMap((values) => [...values.keys()]))) {
  const delta = (baseHistograms[1].get(m) ?? 0) - (baseHistograms[0].get(m) ?? 0);
  if (delta !== 0) histogramDelta.set(m, delta);
}
assert.deepEqual(histogramDelta, new Map([[1, 4], [3, -4], [4, 2]]));

const results = [];
for (let k = 1; k <= 3; k++) {
  const boundary = radix ** k;
  const lifted = seeds.map((points) => encodePower(points, k));
  for (const r of [boundary, boundary + 1, 2 * boundary - 1]) {
    const logs = [];
    const measures = lifted.map((points, i) => {
      const residues = points.map((point) => mod(point, r));
      assert.equal(new Set(residues).size, 8 ** k);
      const counted = pairMultiplicities(residues, r);
      assert.deepEqual(counted, sumPower(baseCounts[i], k, r));
      const countedHistogram = histogram(counted);
      assert.deepEqual(countedHistogram, histogramPower(baseHistograms[i], k));
      logs.push(weightedLog(countedHistogram));
      const measured = stats(counted, residues.length);
      assert.deepEqual(measured, { size: 8 ** k, support: [21, 23][i] ** k,
        peak: 8 ** k, energy: 248 ** k });
      return measured;
    });
    const normalizer = 64 ** k;
    // H(B) - H(A) = [sum m_A log(m_A) - sum m_B log(m_B)] / 64^k.
    for (const prime of new Set([...logs[0].keys(), ...logs[1].keys(), 2, 3])) {
      const difference = (logs[0].get(prime) ?? 0) - (logs[1].get(prime) ?? 0);
      const expected = prime === 2 ? -4 : prime === 3 ? 3 : 0;
      assert.equal(16 * difference, k * normalizer * expected);
    }
    results.push({ k, r, A: measures[0], B: measures[1], shannonGap: `${k} log(27/16) / 16` });
  }
}

console.log(JSON.stringify({ baseHistograms: baseHistograms.map(Object.fromEntries), results }, null, 2));
