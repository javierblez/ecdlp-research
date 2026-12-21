#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for Euler's Partition Theorem & Glaisher's Bijection."""
import hashlib
import json
import pathlib
import sys


def split_two(x: int):
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v, x


def odd_partitions(n: int):
    res = []
    odds = list(range(1, n + 1, 2))

    def dfs(idx, rem, cur):
        if rem == 0:
            res.append(tuple(sorted(cur.items())))
            return
        if idx == len(odds) or odds[idx] > rem:
            return
        k = odds[idx]
        for mult in range(rem // k + 1):
            if mult > 0:
                cur[k] = mult
            dfs(idx + 1, rem - k * mult, cur)
            if mult > 0:
                del cur[k]

    dfs(0, n, {})
    return res


def dist_partitions(n: int):
    res = []

    def dfs(start, rem, cur):
        if rem == 0:
            res.append(tuple(cur))
            return
        for x in range(start, rem + 1):
            cur.append(x)
            dfs(x + 1, rem - x, cur)
            cur.pop()

    dfs(1, n, [])
    return res


def glaisher_fwd(odd_part):
    parts = []
    for k, m in odd_part:
        j = 0
        while m > 0:
            if m & 1:
                parts.append((1 << j) * k)
            m >>= 1
            j += 1
    return tuple(sorted(parts))


def glaisher_inv(dist_part):
    buckets = {}
    for x in dist_part:
        v, k = split_two(x)
        buckets[k] = buckets.get(k, 0) + (1 << v)
    return tuple(sorted(buckets.items()))


def main():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "EulerGlaisherPartition.lean"
    lean_text = lean_file.read_text(encoding="utf-8")
    lean_sha256 = hashlib.sha256(lean_text.encode("utf-8")).hexdigest()

    # Exact verification of Euler's theorem & Glaisher's explicit bijection for all n = 0..28
    counts = {}
    total_bijections = 0
    for n in range(29):
        op = odd_partitions(n)
        dp = dist_partitions(n)
        assert len(op) == len(dp), f"Count mismatch at n={n}: {len(op)} vs {len(dp)}"
        dp_set = set(dp)
        op_set = set(op)
        fwd_images = set()
        for p in op:
            q = glaisher_fwd(p)
            assert sum(q) == n and len(q) == len(set(q)) and q in dp_set
            assert glaisher_inv(q) == p
            fwd_images.add(q)
        assert fwd_images == dp_set
        for q in dp:
            p = glaisher_inv(q)
            assert p in op_set and glaisher_fwd(p) == q
        if n in (0, 5, 10, 15, 20, 25, 28):
            counts[str(n)] = len(op)
        total_bijections += len(op)

    # Known OEIS A000009 values check: Q(10)=10, Q(20)=64, Q(28)=222
    assert counts["10"] == 10 and counts["20"] == 64 and counts["28"] == 222

    out = {
        "lean_file": "EulerGlaisherPartition.lean",
        "lean_sha256": lean_sha256,
        "euler_max_n": 28,
        "sample_counts_A000009": counts,
        "total_bijection_pairs_checked": total_bijections,
        "all_bijections_verified": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    sys.exit(main())
