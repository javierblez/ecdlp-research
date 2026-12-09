import assert from 'node:assert/strict';

function divisors(n) {
  return Array.from({ length: n }, (_, k) => k + 1).filter(d => n % d === 0);
}

const mobiusCache = new Map([[1, 1n]]);
function mobius(n) {
  if (!mobiusCache.has(n)) {
    mobiusCache.set(n, -divisors(n).filter(d => d < n).reduce((sum, d) => sum + mobius(d), 0n));
  }
  return mobiusCache.get(n);
}

function ramanujan(d, g) {
  return divisors(d).filter(e => g % e === 0).reduce((sum, e) => sum + BigInt(e) * mobius(d / e), 0n);
}

function choose(n, k) {
  let result = 1n;
  for (let i = 1; i <= k; i++) result = result * BigInt(n - i + 1) / BigInt(i);
  return result;
}

function multisetCoefficient(n, N, d) {
  return n >= 0 && n % d === 0 ? choose(n / d + N / d - 1, N / d - 1) : 0n;
}

const sign = n => n % 2 === 0 ? 1n : -1n;

function coefficient(n, N, d, omitZero, distinct) {
  if (!distinct) return multisetCoefficient(n, N, d) - (omitZero ? multisetCoefficient(n - 1, N, d) : 0n);
  if (n > N - Number(omitZero)) return 0n;
  const q = Math.floor(n / d);
  if (omitZero) return sign(n + q) * choose(N / d - 1, q);
  return n % d === 0 ? sign(q * (d + 1)) * choose(N / d, q) : 0n;
}

function formula(N, n, g, omitZero, distinct) {
  const numerator = divisors(N).reduce((sum, d) => {
    const coeff = coefficient(n, N, d, omitZero, distinct);
    return sum + ramanujan(d, g) * coeff;
  }, 0n);
  assert.equal(numerator % BigInt(N), 0n);
  return numerator / BigInt(N);
}

function direct(N, maxDegree, omitZero, distinct) {
  const histogram = Array.from({ length: maxDegree + 1 }, () => Array(N).fill(0n));
  histogram[0][0] = 1n;
  for (let label = Number(omitZero); label < N; label++) {
    for (let i = 1; i <= maxDegree; i++) {
      const degree = distinct ? maxDegree + 1 - i : i;
      for (let sum = 0; sum < N; sum++) {
        histogram[degree][(sum + label) % N] += histogram[degree - 1][sum];
      }
    }
  }
  return histogram;
}

function gcd(left, right) {
  while (right !== 0) [left, right] = [right, left % right];
  return left;
}

function productCharacterSum(d, x, y, a, b) {
  return divisors(d).reduce((sum, e) => {
    const dx = gcd(a, e);
    const dy = gcd(b, e);
    if (x % dx !== 0 || y % dy !== 0) return sum;
    return sum + BigInt(dx * dy) * mobius(d / e);
  }, 0n);
}

function checkProduct(a, b, maxDegree, omitZero, distinct) {
  const N = a * b;
  const exponent = N / gcd(a, b);
  const histogram = Array.from({ length: maxDegree + 1 }, () => Array(N).fill(0n));
  histogram[0][0] = 1n;
  for (let label = Number(omitZero); label < N; label++) {
    const x = Math.floor(label / b);
    const y = label % b;
    for (let i = 1; i <= maxDegree; i++) {
      const n = distinct ? maxDegree + 1 - i : i;
      for (let target = 0; target < N; target++) {
        const fromX = Math.floor(target / b);
        const fromY = target % b;
        const added = ((fromX + x) % a) * b + (fromY + y) % b;
        histogram[n][added] += histogram[n - 1][target];
      }
    }
  }

  let checks = 0;
  for (let n = 0; n <= maxDegree; n++) {
    for (let target = 0; target < N; target++) {
      const x = Math.floor(target / b);
      const y = target % b;
      const numerator = divisors(exponent).reduce((sum, d) => {
        const coeff = coefficient(n, N, d, omitZero, distinct);
        return sum + productCharacterSum(d, x, y, a, b) * coeff;
      }, 0n);
      assert.equal(numerator % BigInt(N), 0n);
      assert.equal(numerator / BigInt(N), histogram[n][target], JSON.stringify({ a, b, n, x, y, omitZero }));
      checks++;
    }
    const uniform = histogram[n].every(count => count === histogram[n][0]);
    if (!distinct) {
      assert.equal(uniform, gcd(exponent, omitZero ? n * (n - 1) : n) === 1);
    } else if (n <= N - Number(omitZero)) {
      assert.equal(uniform, !omitZero && gcd(exponent, n) === 1);
    }
  }
  return checks;
}

let checks = 0;
let subsetChecks = 0;
for (let N = 1; N <= 60; N++) {
  for (const omitZero of [false, true]) {
    for (const distinct of [false, true]) {
      const maxDegree = 30;
      const histogram = direct(N, maxDegree, omitZero, distinct);
      for (let n = 0; n <= maxDegree; n++) {
        for (let g = 0; g < N; g++) {
          assert.equal(formula(N, n, g, omitZero, distinct), histogram[n][g],
            JSON.stringify({ N, n, g, omitZero, distinct }));
          if (distinct) subsetChecks++;
          else checks++;
        }
      }
    }
  }
}

let productChecks = 0;
let productSubsetChecks = 0;
let products = 0;
for (let a = 2; a <= 8; a++) {
  for (let b = a; b <= 10; b++) {
    for (const omitZero of [false, true]) {
      productChecks += checkProduct(a, b, 20, omitZero, false);
      productSubsetChecks += checkProduct(a, b, 20, omitZero, true);
    }
    products++;
  }
}

console.log(JSON.stringify({ ok: true, exactCyclicHistogramEntries: checks, cyclicGroupOrders: 60,
  maxDegree: 30, productChecks, products, subsetChecks, productSubsetChecks }));
