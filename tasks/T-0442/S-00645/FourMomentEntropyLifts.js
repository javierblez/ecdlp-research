'use strict'

const assert = require('node:assert/strict')

const RADIX = 73
const MOMENTS = [144n, 628n, 3840n, 31180n]
const SEEDS = [
  {
    name: 'A', positive: [1, 2, 3, 9, 10, 17], support: 45n,
    frequencies: [[1n, 2n], [2n, 20n], [3n, 10n], [4n, 6n], [6n, 6n], [12n, 1n]],
  },
  {
    name: 'B', positive: [1, 2, 5, 6, 14, 18], support: 47n,
    frequencies: [[1n, 8n], [2n, 18n], [4n, 16n], [5n, 2n], [7n, 2n], [12n, 1n]],
  },
]

function countIntegerSums(labels) {
  const counts = new Map()
  for (const a of labels) {
    for (const b of labels) {
      const sum = a + b
      counts.set(sum, (counts.get(sum) ?? 0n) + 1n)
    }
  }
  return counts
}

function multiplicityFrequencies(counts) {
  const frequencies = new Map()
  for (const count of counts.values()) {
    frequencies.set(count, (frequencies.get(count) ?? 0n) + 1n)
  }
  return frequencies
}

function liftLabels(seed, k) {
  let labels = [0]
  for (let j = 0; j < k; j++) {
    labels = labels.flatMap(a => seed.map(b => a + b * RADIX ** j))
  }
  assert.equal(new Set(labels).size, labels.length)
  return labels
}

function tensorHistogram(seedSums, k) {
  let histogram = new Map([[0, 1n]])
  for (let j = 0; j < k; j++) {
    const next = new Map()
    for (const [prefix, prefixCount] of histogram) {
      for (const [digit, digitCount] of seedSums) {
        const sum = prefix + digit * RADIX ** j
        assert(!next.has(sum), 'Balanced radix must separate all sum vectors')
        next.set(sum, prefixCount * digitCount)
      }
    }
    histogram = next
  }
  return histogram
}

function residue(x, modulus) {
  const value = x % modulus
  return value >= 0 ? value : value + modulus
}

function auditModular(labels, product, modulus, k, seed) {
  // The maximum possible count here is below 12^6, so a BigUint64Array is exact.
  const actual = new BigUint64Array(modulus)
  for (const a of labels) {
    for (const b of labels) actual[residue(a + b, modulus)]++
  }
  const expected = new Map()
  for (const [sum, count] of product) {
    const r = residue(sum, modulus)
    assert(!expected.has(r), 'Reduction must preserve distinct balanced sums')
    expected.set(r, count)
  }
  const moments = [0n, 0n, 0n, 0n]
  let peak = 0n
  let support = 0n
  for (let r = 0; r < modulus; r++) {
    const count = actual[r]
    assert.equal(count, expected.get(r) ?? 0n)
    if (count === 0n) continue
    support++
    if (peak < count) peak = count
    for (let j = 0; j < moments.length; j++) moments[j] += count ** BigInt(j + 1)
  }
  assert.deepEqual(moments, MOMENTS.map(moment => moment ** BigInt(k)))
  assert.equal(peak, 12n ** BigInt(k))
  assert.equal(support, seed.support ** BigInt(k))
  return { support: String(support), peak: String(peak), moments: moments.map(String) }
}

const frequencies = []
const summary = []
let modularHistograms = 0n
let orderedPairChecks = 0n
for (const seed of SEEDS) {
  const labels = [...seed.positive, ...seed.positive.map(x => -x)]
  const seedSums = countIntegerSums(labels)
  const frequency = multiplicityFrequencies(seedSums)
  assert.deepEqual(frequency, new Map(seed.frequencies))
  frequencies.push(frequency)

  for (let k = 1; k <= 3; k++) {
    const lifted = liftLabels(labels, k)
    const product = tensorHistogram(seedSums, k)
    const minimumModulus = RADIX ** k
    const boundary = auditModular(lifted, product, minimumModulus, k, seed)
    auditModular(lifted, product, minimumModulus + 1, k, seed)
    modularHistograms += 2n
    orderedPairChecks += 2n * BigInt(lifted.length) ** 2n
    summary.push({ seed: seed.name, k, minimumModulus, ...boundary })
  }
}

const difference = Array.from({ length: 7 }, (_, i) => {
  const r = BigInt(i + 1)
  return (frequencies[1].get(r) ?? 0n) - (frequencies[0].get(r) ?? 0n)
})
assert.deepEqual(difference, [6n, -2n, -10n, 10n, 2n, -6n, 2n])
for (let exponent = 1n; exponent <= 4n; exponent++) {
  assert.equal(difference.reduce((sum, d, i) => sum + d * BigInt(i + 1) ** exponent, 0n), 0n)
}

console.log(JSON.stringify({
  ok: true,
  frequencyDifference: difference.map(String),
  modularHistograms: String(modularHistograms),
  orderedPairChecks: String(orderedPairChecks),
  summary,
}))
