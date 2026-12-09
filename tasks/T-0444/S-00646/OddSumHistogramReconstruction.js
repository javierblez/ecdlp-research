'use strict';

const assert = require('node:assert/strict');

function factorial(n) {
  let value = 1n;
  for (let k = 2n; k <= BigInt(n); k++) value *= k;
  return value;
}

function binomial(n, k) {
  return factorial(n) / (factorial(k) * factorial(n - k));
}

const interpolationCache = new Map();

function interpolation(p) {
  if (interpolationCache.has(p)) return interpolationCache.get(p);
  const scale = factorial(p - 1);
  const kernel = Array(p + 1).fill(0n);
  const oddKernelSum = 1n << BigInt(p - 1);
  for (let j = 1; j <= p; j++) kernel[j] = (j % 2 === 1 ? 1n : -1n) * binomial(p, j);
  const coefficients = Array(p).fill(null);
  for (let j = 1; j < p; j++) {
    let polynomial = [1n];
    let denominator = BigInt(j);
    for (let i = 1; i < p; i++) {
      if (i === j) continue;
      denominator *= BigInt(j - i);
      const next = Array(polynomial.length + 1).fill(0n);
      for (let k = 0; k < polynomial.length; k++) {
        next[k] -= BigInt(i) * polynomial[k];
        next[k + 1] += polynomial[k];
      }
      polynomial = next;
    }
    assert.equal(scale % denominator, 0n);
    coefficients[j] = polynomial.map((value) => value * (scale / denominator));
  }
  const data = { scale, kernel, oddKernelSum, coefficients };
  interpolationCache.set(p, data);
  return data;
}

// Slot zero is unused. It can be recovered by subtracting support size from group order.
function reconstruct(p, moments, oddBins) {
  if (p === 0) return [0];
  const { scale, kernel, oddKernelSum, coefficients } = interpolation(p);
  // The scaled Lagrange solution has h_p = 0 before its parity correction.
  const scaledParticular = Array(p + 1).fill(0n);
  for (let j = 1; j < p; j++) {
    scaledParticular[j] = coefficients[j].reduce((sum, value, k) => sum + value * moments[k + 1], 0n);
  }
  let deficit = BigInt(oddBins) * scale;
  for (let j = 1; j <= p; j += 2) deficit -= scaledParticular[j];
  const denominator = scale * oddKernelSum;
  return scaledParticular.map((value, j) => {
    const numerator = value * oddKernelSum + deficit * kernel[j];
    assert.equal(numerator % denominator, 0n);
    return Number(numerator / denominator);
  });
}

function reconstructWithPeak(p, peakCount, moments, oddBins) {
  if (p === 0) return [0];
  if (p === 1) return [0, peakCount];
  const rest = moments.map((moment, k) => moment - BigInt(peakCount) * BigInt(p) ** BigInt(k));
  return [...reconstruct(p - 1, rest, oddBins - (p % 2) * peakCount), peakCount];
}

function analyze(groupOrder, set) {
  const multiplicities = Array(groupOrder).fill(0);
  for (const a of set) {
    for (const b of set) multiplicities[(a + b) % groupOrder]++;
  }
  const p = Math.max(...multiplicities);
  const h = Array(p + 1).fill(0);
  const doubled = new Set(set.map((a) => (2 * a) % groupOrder));
  for (const [g, count] of multiplicities.entries()) {
    assert.equal(count % 2, Number(doubled.has(g)));
    if (count > 0) h[count]++;
  }
  const moments = Array(p + 1).fill(0n);
  for (let k = 1; k <= p; k++) {
    for (let j = 1; j <= p; j++) moments[k] += BigInt(h[j]) * BigInt(j) ** BigInt(k);
  }
  assert.deepEqual(reconstruct(p, moments.slice(0, p), set.length), h);
  const peakCount = h[p];
  assert.deepEqual(reconstructWithPeak(p, peakCount, moments.slice(0, Math.max(p - 1, 0)), set.length), h);

  const member = new Set(set);
  const symmetric = set.every((a) => member.has((groupOrder - a) % groupOrder));
  const stabilizer = Array.from({ length: groupOrder }, (_, g) => g)
    .filter((g) => set.every((a) => member.has((g + a) % groupOrder)));
  if (symmetric) {
    assert.deepEqual(multiplicities.flatMap((m, g) => m === set.length ? [g] : []), stabilizer);
  }
  return { p, peakCount, h, symmetricAperiodic: set.length > 0 && symmetric && stabilizer.length === 1 };
}

const fixtures = [
  { groupOrder: 7, set: [], expected: [0] },
  { groupOrder: 3, set: [0], expected: [0, 1] },
  { groupOrder: 5, set: [1, 4], expected: [0, 2, 1] },
  { groupOrder: 7, set: [0, 1, 3], expected: [0, 3, 3] },
  { groupOrder: 9, set: [0, 3, 6], expected: [0, 0, 0, 3] },
];
for (const { groupOrder, set, expected } of fixtures) assert.deepEqual(analyze(groupOrder, set).h, expected);

let subsets = 0;
let knownPeakReductions = 0;
let symmetricAperiodic = 0;
for (let groupOrder = 1; groupOrder <= 13; groupOrder += 2) {
  for (let mask = 0; mask < 2 ** groupOrder; mask++) {
    const set = Array.from({ length: groupOrder }, (_, a) => a).filter((a) => mask & (1 << a));
    const result = analyze(groupOrder, set);
    if (result.p >= 2) knownPeakReductions++;
    if (result.symmetricAperiodic) {
      assert.equal(result.p, set.length);
      assert.equal(result.peakCount, 1);
      symmetricAperiodic++;
    }
    subsets++;
  }
}

console.log(JSON.stringify({ subsets, knownPeakReductions, symmetricAperiodic, fixtures: fixtures.length }));
