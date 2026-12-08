import assert from 'node:assert/strict';

const mod = (value, modulus) => ((value % modulus) + modulus) % modulus;

function invertUnit(value, modulus) {
  let remainder = modulus;
  let nextRemainder = mod(value, modulus);
  let coefficient = 0n;
  let nextCoefficient = 1n;
  while (nextRemainder !== 0n) {
    const quotient = remainder / nextRemainder;
    [remainder, nextRemainder] = [nextRemainder, remainder - quotient * nextRemainder];
    [coefficient, nextCoefficient] = [nextCoefficient, coefficient - quotient * nextCoefficient];
  }
  assert.equal(remainder, 1n);
  return mod(coefficient, modulus);
}

function chart(prime, precision, a, b) {
  const modulus = prime ** BigInt(precision);
  const points = [[0n, 0n]];
  let place = prime;
  for (let j = 1; j < precision; j++) {
    const next = [];
    const nextModulus = place * prime;
    for (let x = 0n; x < nextModulus; x += prime) {
      const [, previousW] = points[Number(x % place / prime)];
      let found = null;
      for (let digit = 0n; digit < prime; digit++) {
        const w = previousW + digit * place;
        const equation = w - x ** 3n - a * x * w ** 2n - b * w ** 3n;
        if (equation % nextModulus !== 0n) continue;
        assert.equal(found, null);
        found = [x, w];
      }
      assert.notEqual(found, null);
      next.push(found);
    }
    points.splice(0, points.length, ...next);
    place = nextModulus;
  }

  function add([x, w], [y, v]) {
    const denominator = 1n - a * x * (w + v) - b * (w * w + w * v + v * v);
    const alpha = mod((x * x + x * y + y * y + a * v * v) * invertUnit(denominator, modulus), modulus);
    const beta = mod(w - alpha * x, modulus);
    assert.equal(mod(alpha * y + beta, modulus), v);

    const leading = 1n + a * alpha * alpha + b * alpha ** 3n;
    const sumOfIntersections = mod(-beta * (2n * a * alpha + 3n * b * alpha * alpha)
      * invertUnit(leading, modulus), modulus);
    const third = mod(sumOfIntersections - x - y, modulus);
    const sumX = mod(-third, modulus);
    const sumW = mod(-alpha * third - beta, modulus);
    const sum = points[Number(sumX / prime)];
    assert.deepEqual(sum, [sumX, sumW]);
    return sum;
  }

  function multiply(point, multiplier) {
    if (multiplier < 0n) {
      point = point.map(value => mod(-value, modulus));
      multiplier = -multiplier;
    }
    let result = points[0];
    while (multiplier > 0n) {
      if (multiplier % 2n === 1n) result = add(result, point);
      multiplier /= 2n;
      if (multiplier > 0n) point = add(point, point);
    }
    return result;
  }

  return { points, multiply };
}

function reducedCurveOrder(prime, a, b) {
  let count = 1;
  for (let x = 0n; x < prime; x++) {
    for (let y = 0n; y < prime; y++) {
      if ((y * y - x ** 3n - a * x - b) % prime === 0n) count++;
    }
  }
  return count;
}

function depth(value, prime, cap) {
  if (value === 0n) return cap;
  let result = 0;
  while (result < cap && value % prime === 0n) {
    result++;
    value /= prime;
  }
  return result;
}

const models = [
  { prime: 5n, a: 2n, b: 4n, reduction: 'ordinary' },
  { prime: 5n, a: 0n, b: 2n, reduction: 'supersingular' },
  { prime: 7n, a: 0n, b: 1n, reduction: 'ordinary' },
  { prime: 7n, a: 1n, b: 0n, reduction: 'supersingular' },
];
const counts = { models: models.length, distributions: 0, pointMultiplications: 0, encounteredSaturation: 0 };
const reducedOrders = [];
for (const { prime, a, b, reduction } of models) {
  assert.notEqual(mod(4n * a ** 3n + 27n * b ** 2n, prime), 0n);
  const order = reducedCurveOrder(prime, a, b);
  assert.equal((Number(prime) + 1 - order) % Number(prime) === 0, reduction === 'supersingular');
  reducedOrders.push({ prime: Number(prime), a: Number(a), b: Number(b), order, reduction });

  for (let k = 1; k <= 5; k++) {
    const modulus = prime ** BigInt(k);
    const { points, multiply } = chart(prime, k, a, b);
    assert.equal(points.length, Number(modulus / prime));
    const multipliers = [2n, -3n, prime, -prime, prime ** 2n, 2n * prime ** 2n];
    const actualByMultiplier = multipliers.map(multiplier => points.map(point => {
      const [x] = point;
      const [image] = multiply(point, multiplier);
      assert.equal(depth(image, prime, k), Math.min(k, depth(x, prime, k) + depth(multiplier, prime, k)));
      counts.pointMultiplications++;
      return image;
    }));

    for (let j = 1; j <= k; j++) {
      const step = prime ** BigInt(j);
      for (const [index, multiplier] of multipliers.entries()) {
        const imageDepth = Math.min(k, j + depth(multiplier, prime, k));
        const imageStep = prime ** BigInt(imageDepth);
        const fiberSize = Number(imageStep / step);
        const actual = new Map();
        const additive = new Map();
        for (let x = 0n; x < modulus; x += step) {
          const image = actualByMultiplier[index][Number(x / prime)];
          actual.set(image, (actual.get(image) ?? 0) + 1);
          const additiveImage = mod(multiplier * x, modulus);
          additive.set(additiveImage, (additive.get(additiveImage) ?? 0) + 1);
        }
        assert.deepEqual(actual, additive);
        assert.equal(actual.size, Number(modulus / imageStep));
        for (let x = 0n; x < modulus; x += imageStep) {
          assert.equal(actual.get(x), fiberSize);
        }
        counts.distributions++;
        if (imageStep === modulus) counts.encounteredSaturation++;
      }
    }
  }
}

console.log(JSON.stringify({ ok: true, ...counts, reducedOrders }));
