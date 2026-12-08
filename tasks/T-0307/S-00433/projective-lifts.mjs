import assert from 'node:assert/strict';

const p = 5;
const a = 1;
const b = 1;
const mod = (x, q) => ((x % q) + q) % q;
const key = (point) => point.join(',');

function normalizedPoints(q) {
  const points = [];
  for (let x = 0; x < q; x++) {
    for (let y = 0; y < q; y++) {
      if (mod(y * y - x ** 3 - a * x - b, q) === 0) points.push([x, y, 1]);
    }
  }
  for (let x = 0; x < q; x += p) {
    for (let z = 0; z < q; z += p) {
      if (mod(z - x ** 3 - a * x * z * z - b * z ** 3, q) === 0) points.push([x, 1, z]);
    }
  }
  return points;
}

function checkPrimitiveTriples(q, points) {
  const units = Array.from({ length: q }, (_, u) => u).filter(u => u % p !== 0);
  function orbitKey(triple) {
    let least = q ** 3;
    for (const u of units) {
      const [x, y, z] = triple.map(t => mod(u * t, q));
      least = Math.min(least, (x * q + y) * q + z);
    }
    return least;
  }
  const classes = new Map();
  for (let x = 0; x < q; x++) for (let y = 0; y < q; y++) for (let z = 0; z < q; z++) {
    if (x % p === 0 && y % p === 0 && z % p === 0) continue;
    if (mod(y * y * z - x ** 3 - a * x * z * z - b * z ** 3, q) !== 0) continue;
    const id = orbitKey([x, y, z]);
    classes.set(id, (classes.get(id) ?? 0) + 1);
  }
  const normalizedKeys = new Set(points.map(orbitKey));
  assert.equal(normalizedKeys.size, points.length);
  assert.equal(classes.size, normalizedKeys.size);
  for (const id of normalizedKeys) assert.equal(classes.get(id), units.length);
  return { classes: classes.size, orbitSize: units.length, primitiveTriples: classes.size * units.length };
}

const levels = Array.from({ length: 4 }, (_, i) => normalizedPoints(p ** (i + 1)));
const checkedReductions = [];
for (let k = 1; k <= levels.length; k++) {
  for (let j = 1; j <= k; j++) {
    const fibers = new Map(levels[j - 1].map(point => [key(point), 0]));
    for (const point of levels[k - 1]) {
      const id = key(point.map(t => mod(t, p ** j)));
      assert(fibers.has(id));
      fibers.set(id, fibers.get(id) + 1);
    }
    const expected = p ** (k - j);
    for (const count of fibers.values()) assert.equal(count, expected);
    checkedReductions.push({ k, j, image: fibers.size, fiberSize: expected });
  }
}

assert.deepEqual(levels.map(points => points.length), [9, 45, 225, 1125]);
const infinityLift = [5, 1, 125];
assert(levels[3].some(point => key(point) === key(infinityLift)));
const primitiveCheck = checkPrimitiveTriples(25, levels[1]);
console.log(JSON.stringify({ ok: true, model: { p, a, b }, totals: levels.map(points => points.length), checkedReductions, primitiveCheck, infinityLift }));
