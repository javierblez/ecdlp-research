import assert from 'node:assert/strict';

let seed = 0x1e2d3c4b;

function randomInt(bound) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return Math.floor(seed / 2 ** 32 * bound);
}

function randomTree(size, cap, remaining, possible, validLeaf) {
  if (remaining === 0 || possible.length <= 1 || randomInt(4) === 0) {
    const guess = validLeaf && possible.length > 0
      ? possible[randomInt(possible.length)] : randomInt(size + 1) - 1;
    return { guess };
  }
  const count = randomInt(cap + 1);
  const positive = new Set();
  while (positive.size < count) positive.add(randomInt(size));
  return {
    positive,
    yes: randomTree(size, cap, remaining - 1, possible.filter(label => positive.has(label)), validLeaf),
    no: randomTree(size, cap, remaining - 1, possible.filter(label => !positive.has(label)), validLeaf),
  };
}

function run(tree, label) {
  let cost = 0;
  while (!('guess' in tree)) {
    tree = tree.positive.has(label) ? tree.yes : tree.no;
    cost++;
  }
  return { cost, correct: tree.guess === label };
}

const totals = { ok: true, priors: 0, treeSeeds: 0, exactTailChecks: 0, exactMaxMassChecks: 0, squaredMassChecks: 0 };
for (let fixture = 0; fixture < 720; fixture++) {
  const size = 1 + randomInt(20);
  const cap = 1 + randomInt(Math.min(4, size));
  const maxDepth = 1 + randomInt(9);
  const count = 1 + randomInt(5);
  const weights = Array.from({ length: size }, () => fixture % 3 === 0 ? 1n : BigInt(1 + randomInt(60)));
  const totalWeight = weights.reduce((sum, weight) => sum + weight, 0n);
  const ordered = weights.slice().sort((x, y) => x > y ? -1 : x < y ? 1 : 0);
  const squaredWeight = weights.reduce((sum, weight) => sum + weight ** 2n, 0n);
  const maximumWeight = ordered[0];
  const priors = Array.from({ length: count }, () => BigInt(1 + randomInt(6)));
  const priorSum = priors.reduce((sum, weight) => sum + weight, 0n);
  const results = priors.map(() => {
    const possible = Array.from({ length: size }, (_, i) => i);
    const tree = randomTree(size, cap, maxDepth, possible, fixture % 2 === 0);
    return weights.map((_, label) => run(tree, label));
  });
  totals.treeSeeds += priors.length;

  let success = 0n;
  let aggregateCost = 0n;
  for (const [i, outcomes] of results.entries()) {
    for (const [label, { cost, correct }] of outcomes.entries()) {
      const jointWeight = priors[i] * weights[label];
      if (correct) success += jointWeight;
      aggregateCost += BigInt(cost) * jointWeight;
    }
  }

  let capacity = 1;
  let lower = 0n;
  for (let h = 0; h <= maxDepth + 1; h++) {
    const top = ordered.slice(0, capacity).reduce((sum, weight) => sum + weight, 0n);
    let tailCost = 0n;
    for (const [i, outcomes] of results.entries()) {
      let head = 0n;
      for (const [label, { cost, correct }] of outcomes.entries()) {
        if (cost > h) tailCost += priors[i] * weights[label];
        else if (correct) head += weights[label];
      }
      assert(head <= top);
      totals.exactTailChecks++;
    }
    const required = success > top * priorSum ? success - top * priorSum : 0n;
    assert(tailCost >= required);
    lower += required;
    capacity += Math.min(cap, capacity);
  }
  assert(aggregateCost >= lower);

  const positive = success > maximumWeight * priorSum ? success - maximumWeight * priorSum : 0n;
  assert(2n * BigInt(cap) * maximumWeight * priorSum * aggregateCost >= positive ** 2n);
  totals.exactMaxMassChecks++;

  const normalizer = Number(totalWeight * priorSum);
  const probability = Number(success) / normalizer;
  const collision = Number(squaredWeight) / Number(totalWeight ** 2n);
  const expected = Number(aggregateCost) / normalizer;
  if (probability > Math.sqrt(collision)) {
    const bound = (probability ** 3 / (3 * collision) - probability + 2 * Math.sqrt(collision) / 3) / cap;
    assert(expected + 1e-12 >= bound);
    totals.squaredMassChecks++;
  }
  totals.priors++;
}

assert(totals.squaredMassChecks > 0);
console.log(JSON.stringify(totals));
