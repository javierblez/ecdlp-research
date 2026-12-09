import assert from 'node:assert/strict';

const mod = (x, p) => ((x % p) + p) % p;
const key = exponent => exponent.join(',');

function monicRemainder(B, m, p) {
  let coefficients = Array.from({ length: m }, () => new Map());
  coefficients[0].set(key(Array(m).fill(0)), 1);
  for (let power = 0; power < B; power++) {
    const top = coefficients[m - 1];
    coefficients = [new Map(), ...coefficients.slice(0, -1)];
    for (let i = 1; i <= m; i++) {
      for (const [encoded, value] of top) {
        const exponent = encoded.split(',').map(Number);
        exponent[i - 1]++;
        const coordinate = key(exponent);
        const coefficient = coefficients[m - i];
        const newValue = mod((coefficient.get(coordinate) ?? 0) + (i % 2 ? value : -value), p);
        if (newValue) coefficient.set(coordinate, newValue);
        else coefficient.delete(coordinate);
      }
    }
  }
  return coefficients.map((terms, j) => ({ weight: B - j,
    terms: [...terms].map(([encoded, coefficient]) => [encoded.split(',').map(Number), coefficient]) }));
}

function weightedMonomials(m) {
  const cache = new Map();
  return function monomials(weight) {
    if (weight < 0) return [];
    if (cache.has(weight)) return cache.get(weight);
    const list = [];
    function choose(i, remaining, values) {
      if (i === 0) {
        if (remaining === 0) list.push(values);
        return;
      }
      for (let exponent = 0; i * exponent <= remaining; exponent++) {
        choose(i - 1, remaining - i * exponent, [exponent, ...values]);
      }
    }
    choose(m, weight, []);
    cache.set(weight, list);
    return list;
  };
}

function reducer(p, pivots = new Map()) {
  function reduce(row) {
    for (let i = 0; i < row.length; i++) {
      if (!row[i]) continue;
      const pivot = pivots.get(i);
      if (!pivot) return i;
      const scale = row[i];
      for (let j = i; j < row.length; j++) row[j] = mod(row[j] - scale * pivot[j], p);
    }
    return -1;
  }
  return {
    contains(row) { return reduce(row) < 0; },
    add(row) {
      const col = reduce(row);
      if (col < 0) return;
      let scale = 1;
      while (scale * row[col] % p !== 1) scale++;
      pivots.set(col, row.map(x => x * scale % p));
    },
    rank() { return pivots.size; },
    copy() { return reducer(p, new Map(pivots)); },
  };
}

function gradedIdeal(generators, monomials, p) {
  const cache = new Map();
  return function graded(weight) {
    if (cache.has(weight)) return cache.get(weight);
    const coordinates = monomials(weight);
    const index = new Map(coordinates.map((e, i) => [key(e), i]));
    const basis = reducer(p);
    function row(terms, multiplier) {
      const vector = Array(coordinates.length).fill(0);
      for (const [e, coeff] of terms) {
        const col = index.get(key(e.map((a, i) => a + multiplier[i])));
        assert.notEqual(col, undefined);
        vector[col] = coeff;
      }
      return vector;
    }
    for (const gen of generators) {
      for (const multiplier of monomials(weight - gen.weight)) basis.add(row(gen.terms, multiplier));
    }
    const result = { basis, row, dimension: coordinates.length - basis.rank() };
    cache.set(weight, result);
    return result;
  };
}

const gaussianCache = new Map();
function gaussian(B, m) {
  if (m < 0 || m > B) return [];
  if (m === 0 || m === B) return [1];
  const id = `${B},${m}`;
  if (gaussianCache.has(id)) return gaussianCache.get(id);
  const left = gaussian(B - 1, m - 1);
  const right = gaussian(B - 1, m);
  const result = Array.from({ length: Math.max(left.length, m + right.length) },
    (_, i) => (left[i] ?? 0) + (right[i - m] ?? 0));
  gaussianCache.set(id, result);
  return result;
}

const totals = { characteristics: [2, 3, 5], systems: 0, homogeneousGenerators: 0,
  hilbertPieces: 0, colonPieces: 0, colonInclusions: 0, powerQuotientPieces: 0 };
for (const p of totals.characteristics) {
  for (let m = 1; m <= 4; m++) {
    const monomials = weightedMonomials(m);
    const ideals = new Map();
    for (let B = m; B <= m + 4; B++) {
      const generators = monicRemainder(B, m, p);
      for (const gen of generators) {
        assert(gen.terms.length > 0);
        for (const [e] of gen.terms) assert.equal(e.reduce((sum, a, i) => sum + a * (i + 1), 0), gen.weight);
        totals.homogeneousGenerators++;
      }
      const piece = gradedIdeal(generators, monomials, p);
      ideals.set(B, { generators, piece });
      const top = m * (B - m);
      let dimension = 0;
      for (let d = 0; d <= top + 2; d++) {
        assert.equal(piece(d).dimension, gaussian(B, m)[d] ?? 0);
        dimension += piece(d).dimension;
        totals.hilbertPieces++;
      }
      let binomial = 1;
      for (let i = 1; i <= m; i++) binomial = binomial * (B - i + 1) / i;
      assert.equal(dimension, binomial);
      assert(piece(top).dimension > 0);

      const emPower = q => Array.from({ length: m }, (_, i) => i === m - 1 ? q : 0);
      for (let q = 0; q <= B - m + 2; q++) {
        const earlier = ideals.get(B - q);
        const reference = earlier?.generators ?? [{ weight: 0, terms: [[emPower(0), 1]] }];
        for (const gen of reference) {
          const target = piece(gen.weight + m * q);
          assert(target.basis.contains(target.row(gen.terms, emPower(q))));
          totals.colonInclusions++;
        }
        for (let d = 0; d <= top + 2; d++) {
          const target = piece(d + m * q);
          const extended = target.basis.copy();
          for (const mono of monomials(d)) extended.add(target.row([[mono, 1]], emPower(q)));
          const imageRank = extended.rank() - target.basis.rank();
          assert.equal(imageRank, earlier?.piece(d).dimension ?? 0);
          assert.equal(target.dimension - imageRank, (gaussian(B, m)[d + m * q] ?? 0)
            - (earlier ? (gaussian(B - q, m)[d] ?? 0) : 0));
          totals.colonPieces++;
          totals.powerQuotientPieces++;
        }
      }
      totals.systems++;
    }
  }
}

console.log(JSON.stringify({ ok: true, ...totals }));
