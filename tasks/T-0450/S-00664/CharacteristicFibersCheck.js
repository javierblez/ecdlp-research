const assert = require('node:assert/strict');

function field(p, lowerCoefficients) {
  const degree = lowerCoefficients.length;
  const size = p ** degree;
  const elements = Array.from({ length: size }, (_, i) => i);
  const mod = (x) => ((x % p) + p) % p;
  if (degree > 1) {
    // A degree-two or degree-three polynomial is irreducible exactly when it has no base-field root.
    for (let x = 0; x < p; x++) {
      assert.notEqual(mod(x ** degree + lowerCoefficients.reduce((s, a, i) => s + a * x ** i, 0)), 0);
    }
  }
  const digits = elements.map((a) => lowerCoefficients.map((_, i) => Math.floor(a / p ** i) % p));
  const encode = (a) => a.reduce((sum, c, i) => sum + mod(c) * p ** i, 0);
  const add = (a, b) => encode(digits[a].map((x, i) => x + digits[b][i]));
  const neg = (a) => encode(digits[a].map((x) => -x));
  const sub = (a, b) => add(a, neg(b));
  const mul = (a, b) => {
    const product = Array(2 * degree - 1).fill(0);
    digits[a].forEach((x, i) => digits[b].forEach((y, j) => { product[i + j] += x * y; }));
    for (let i = product.length - 1; i >= degree; i--) {
      lowerCoefficients.forEach((c, j) => { product[i - degree + j] -= product[i] * c; });
    }
    return encode(product.slice(0, degree));
  };
  const power = (a, n) => {
    let result = 1;
    for (; n > 0; n = Math.floor(n / 2)) {
      if (n % 2 !== 0) result = mul(result, a);
      a = mul(a, a);
    }
    return result;
  };
  const div = (a, b) => {
    assert.notEqual(b, 0);
    return mul(a, power(b, size - 2));
  };
  return { p, degree, size, elements, digits, add, neg, sub, mul, power, div, lowerCoefficients };
}

function curve(F, b) {
  const { add, neg, sub, mul, power, div } = F;
  const points = [null];
  const squares = new Map();
  for (const y of F.elements) {
    const square = mul(y, y);
    if (!squares.has(square)) squares.set(square, []);
    squares.get(square).push(y);
  }
  for (const x of F.elements) {
    for (const y of squares.get(add(power(x, 3), b)) ?? []) points.push([x, y]);
  }
  function plus(P, Q) {
    if (P === null) return Q;
    if (Q === null) return P;
    const [x, y] = P;
    const [u, v] = Q;
    if (x === u && y === neg(v)) return null;
    const slope = x === u ? div(mul(3, mul(x, x)), mul(2, y)) : div(sub(v, y), sub(u, x));
    const nextX = sub(sub(mul(slope, slope), x), u);
    return [nextX, sub(mul(slope, sub(x, nextX)), y)];
  }
  function scalar(n, P) {
    let result = null;
    for (let i = 0; i < n; i++) result = plus(result, P);
    return result;
  }
  const t = (P) => P === null ? 'infinity' : power(P[0], 3);
  return { points, scalar, t };
}

function ordinary(F, expectedCount) {
  const E = curve(F, 5);
  assert.equal(E.points.length, expectedCount);
  const fibers = new Map();
  const quotientIndex = (t) => t === 'infinity' ? 6 : t === 0 ? 3 : t === F.neg(5) ? 2 : 1;
  let kernelCount = 0;
  const targets = new Map();
  for (const P of E.points) {
    const Q = E.scalar(7, P);
    if (Q === null) kernelCount++;
    const source = E.t(P);
    const target = E.t(Q);
    if (targets.has(source)) assert.equal(targets.get(source), target);
    targets.set(source, target);
    const localDegree = 7 * quotientIndex(target) / quotientIndex(source);
    assert(Number.isInteger(localDegree));
    if (!fibers.has(target)) fibers.set(target, { Q, roots: new Map() });
    fibers.get(target).roots.set(source, localDegree);
  }
  assert.equal(kernelCount, 7);
  return fibers;
}

function verifyFiber(F, fibers, target, expected) {
  const { Q, roots } = fibers.get(target);
  const multiplicities = [...roots.values()].sort((a, b) => a - b);
  assert.deepEqual(multiplicities, expected);
  assert.equal(multiplicities.reduce((a, b) => a + b, 0), 49);
  const show = (x) => x === 'infinity' ? x : F.digits[x];
  return { fieldSize: F.size, target: show(target),
    imagePoint: Q === null ? 'infinity' : Q.map(show),
    preimages: [...roots.keys()].map(show), localDegrees: multiplicities };
}

const F7 = field(7, [0]);
const F49 = field(7, [2, 0]); // u² - 5
const F343 = field(7, [5, 0, 0]); // v³ - 2
const over7 = ordinary(F7, 7);
const over49 = ordinary(F49, 63);
const over343 = ordinary(F343, 364);
const generic = [...over49.keys()].find((t) => t !== 'infinity' && t !== 0 && t !== 2);
assert.notEqual(generic, undefined);
const ordinaryFibers = [
  verifyFiber(F7, over7, 'infinity', [7, 42]),
  verifyFiber(F49, over49, 0, [7, 21, 21]),
  verifyFiber(F343, over343, 2, [7, 14, 14, 14]),
  verifyFiber(F49, over49, generic, [7, 7, 7, 7, 7, 7, 7]),
];

const F125 = field(5, [1, 1, 0]); // w³ + w + 1
const E125 = curve(F125, 1);
const E5 = curve(field(5, [0]), 1);
assert.equal(E5.points.length, 6);
assert.equal(E125.points.length, 126);
let nontrivial = 0;
for (const P of E125.points) {
  const image = E125.scalar(5, P);
  const expected = P === null ? null : [F125.power(P[0], 25), F125.neg(F125.power(P[1], 25))];
  assert.deepEqual(image, expected);
  const start = E125.t(P);
  const target = start === 'infinity' ? start : F125.power(start, 25);
  assert.equal(E125.t(image), target);
  if (target !== start) nontrivial++;
}
assert(nontrivial > 0);
console.log(JSON.stringify({ ordinaryFibers, supersingular: { p: 5, extensionDegree: F125.degree,
  irreduciblePolynomial: 'w^3 + w + 1', points: E125.points.length,
  nontrivialQuotientFrobeniusCases: nontrivial } }, null, 2));
