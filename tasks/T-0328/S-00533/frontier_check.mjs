import assert from 'node:assert/strict';

let state = 0x31a7de98;
function randomInt(bound) {
  state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
  return Math.floor(state / 2 ** 32 * bound);
}

function size(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function family(blocks, withOutsideLabels) {
  const queries = new Set();
  for (let block = 0; block < blocks; block++) {
    queries.add(7 << (3 * block));
    for (let x = 0; x < 3; x++) {
      for (let y = x + 1; y < 3; y++) {
        const one = randomInt(2) ? x : y;
        const other = one === x ? y : x;
        let query = 1 << (3 * block + one);
        if (withOutsideLabels) {
          for (let i = randomInt(3); i > 0; i--) {
            const index = randomInt(3 * blocks);
            if (index !== 3 * block + other) query |= 1 << index;
          }
        }
        queries.add(query);
      }
    }
  }
  return queries;
}

function exactCosts(universe, queries) {
  const memo = new Map([[0, [0]]]);

  function solve(mask) {
    if (memo.has(mask)) return memo.get(mask);
    const n = size(mask);
    const best = Array(n + 1).fill(Infinity);
    best[0] = 0;
    best[1] = 0;

    for (const query of queries) {
      const yes = mask & query;
      const no = mask & ~query;
      if (!yes || !no) continue;
      const py = solve(yes);
      const pn = solve(no);
      for (let ky = 0; ky < py.length; ky++) {
        for (let kn = 0; kn < pn.length; kn++) {
          const cost = n + py[ky] + pn[kn];
          best[ky + kn] = Math.min(best[ky + kn], cost);
        }
      }
    }
    memo.set(mask, best);
    return best;
  }

  const best = solve(universe);
  return { best, states: memo.size };
}

const totals = { fixtures: 0, abstractStates: 0, successCostChecks: 0, exactMixtureChecks: 0 };
const examples = [];
for (let fixture = 0; fixture < 96; fixture++) {
  const blocks = 1 + fixture % 4;
  const n = 3 * blocks;
  const fullCost = (3 * blocks * blocks + 13 * blocks - 6) / 2;
  const queries = family(blocks, fixture % 2 !== 0);
  for (const query of queries) assert(size(query) <= 3);

  const { best, states } = exactCosts((1 << n) - 1, queries);
  assert.equal(best[n], fullCost);
  for (let k = 1; k <= n; k++) {
    assert(Number.isFinite(best[k]));
    assert((n - 1) * best[k] >= fullCost * (k - 1));
    totals.successCostChecks++;
  }

  for (let fullSeeds = 0; fullSeeds <= 9; fullSeeds++) {
    for (let guessSeeds = 0; guessSeeds <= 9; guessSeeds++) {
      if (fullSeeds + guessSeeds === 0) continue;
      const hits = fullSeeds * n + guessSeeds;
      const total = fullSeeds * fullCost;
      assert.equal((n - 1) * total + fullCost * (fullSeeds + guessSeeds), fullCost * hits);
      totals.exactMixtureChecks++;
    }
  }

  if (fixture < 4) examples.push({ n, best });
  totals.fixtures++;
  totals.abstractStates += states;
}

console.log(JSON.stringify({ ok: true, ...totals, examples }));
