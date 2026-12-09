const assert = require('node:assert/strict');

const sum = (values) => values.reduce((a, b) => a + b, 0);
const pairCount = (n) => n * (n - 1) / 2;
const factorial = (n) => {
  let value = 1n;
  for (let i = 2; i <= n; i++) value *= BigInt(i);
  return value;
};
const factorialProduct = (sizes) => sizes.reduce((value, n) => value * factorial(n), 1n);
const addWeight = (histogram, score, weight) =>
  histogram.set(score, (histogram.get(score) ?? 0n) + weight);
const mass = (histogram) => [...histogram.values()].reduce((a, b) => a + b, 0n);
const asObject = (histogram) => Object.fromEntries([...histogram].map(([w, v]) => [w, String(v)]));

function* allocations(capacities, slots, index = 0, prefix = []) {
  if (index === capacities.length) {
    if (slots === 0) yield prefix;
    return;
  }
  for (let count = 0; count <= Math.min(slots, capacities[index]); count++) {
    yield* allocations(capacities, slots - count, index + 1, [...prefix, count]);
  }
}

function dynamicDistribution(counts, batches) {
  assert.equal(sum(counts), sum(batches));
  const identifier = (remaining) => remaining.join(',');
  let states = new Map([[identifier(counts), {
    remaining: counts, histogram: new Map([[0, 1n]]),
  }]]);
  for (const size of batches) {
    const next = new Map();
    for (const { remaining, histogram } of states.values()) {
      for (const column of allocations(remaining, size)) {
        const rest = remaining.map((count, i) => count - column[i]);
        const key = identifier(rest);
        if (!next.has(key)) next.set(key, { remaining: rest, histogram: new Map() });
        const target = next.get(key).histogram;
        const weight = factorial(size) / factorialProduct(column);
        const increase = sum(column.map(pairCount));
        for (const [w, oldWeight] of histogram) addWeight(target, w + increase, oldWeight * weight);
      }
    }
    states = next;
  }
  return states.get(identifier(counts.map(() => 0))).histogram;
}

function permutationDistribution(counts, batches) {
  // Distinguish the indices of observations even when their labels agree.
  const labels = counts.flatMap((count, i) => Array(count).fill(i));
  const slots = [];
  batches.forEach((size, batch) => { for (let i = 0; i < size; i++) slots.push(batch); });
  const used = labels.map(() => false);
  const selected = [];
  const histogram = new Map();
  function visit(position) {
    if (position === labels.length) {
      let w = 0;
      for (let i = 0; i < slots.length; i++) {
        for (let j = i + 1; j < slots.length && slots[j] === slots[i]; j++) {
          if (selected[i] === selected[j]) w++;
        }
      }
      addWeight(histogram, w, 1n);
      return;
    }
    for (let index = 0; index < labels.length; index++) {
      if (used[index]) continue;
      used[index] = true;
      selected[position] = labels[index];
      visit(position + 1);
      used[index] = false;
    }
  }
  visit(0);
  return histogram;
}

function fraction(n, d) {
  let x = n < 0n ? -n : n;
  let y = d;
  while (y !== 0n) [x, y] = [y, x % y];
  return d === x ? String(n / x) : `${n / x}/${d / x}`;
}

function check(counts, batches) {
  const dp = dynamicDistribution(counts, batches);
  const full = permutationDistribution(counts, batches);
  const transpose = dynamicDistribution(batches, counts);
  const N = sum(counts);
  const dpMass = mass(dp);
  const transposeMass = mass(transpose);
  const permutations = factorial(N);
  const repeated = factorialProduct(counts);
  assert.equal(dpMass, permutations / repeated);
  assert.equal(transposeMass, permutations / factorialProduct(batches));
  assert.equal(mass(full), permutations);
  for (const w of new Set([...dp.keys(), ...full.keys(), ...transpose.keys()])) {
    assert.equal((dp.get(w) ?? 0n) * repeated, full.get(w) ?? 0n);
    assert.equal((dp.get(w) ?? 0n) * transposeMass, (transpose.get(w) ?? 0n) * dpMass);
  }
  const weighted = [...dp].reduce(([first, second, tail], [w, count]) => {
    const score = BigInt(w);
    return [first + score * count, second + score * score * count, tail + (w >= 4 ? count : 0n)];
  }, [0n, 0n, 0n]);
  const [first, second, tail] = weighted;
  return { counts, batches, permutations: String(permutations), assignments: String(dpMass),
    transposeAssignments: String(transposeMass), histogram: asObject(dp),
    mean: fraction(first, dpMass), second: fraction(second, dpMass),
    variance: fraction(second * dpMass - first * first, dpMass * dpMass),
    probabilityAtLeastFour: fraction(tail, dpMass) };
}

const results = [
  check([4, 2, 1, 1], [4, 3, 1]),
  check([3, 2, 1], [3, 2, 1]),
  check([2, 2, 2, 1], [4, 2, 1]),
  check([3, 0, 2, 1], [0, 2, 0, 3, 1]),
  check([4], [2, 1, 1]),
  check([2, 2], [1, 1, 1, 1]),
  check([3, 2, 1], [6]),
  check([], []),
  check([], [0, 0]),
  check([0, 0], []),
  check([0, 0], [0]),
];
const [previous, balanced] = results;
assert.deepEqual([previous.mean, previous.second, previous.variance, previous.probabilityAtLeastFour],
  ['9/4', '867/140', '633/560', '4/35']);
assert.deepEqual([balanced.mean, balanced.second, balanced.variance], ['16/15', '53/30', '283/450']);
console.log(JSON.stringify(results, null, 2));
