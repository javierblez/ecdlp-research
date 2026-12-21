#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for Euler's Pentagonal Number Theorem & Franklin's Involution."""
import hashlib
import json
import pathlib
import sys


def dist_parts(n: int):
    res = []

    def dfs(start, rem, cur):
        if rem == 0:
            res.append(frozenset(cur))
            return
        for x in range(start, rem + 1):
            cur.append(x)
            dfs(x + 1, rem - x, cur)
            cur.pop()

    dfs(1, n, [])
    return res


def slope(S: frozenset[int]) -> int:
    M = max(S)
    t = 0
    while (M - t) in S:
        t += 1
    return t


def is_pentagonal(S: frozenset[int]) -> bool:
    if not S:
        return True
    k = len(S)
    return S == frozenset(range(k, 2 * k)) or S == frozenset(range(k + 1, 2 * k + 1))


def franklin_step(S: frozenset[int]) -> frozenset[int]:
    b = min(S)
    M = max(S)
    s = slope(S)
    if b <= s:
        return (S - {b, M + 1 - b}) | {M + 1}
    else:
        return (S - {M}) | {s, M - s}


def pentagonal_sign(n: int) -> int:
    if n == 0:
        return 1
    k = 1
    while True:
        pn = k * (3 * k - 1) // 2
        pp = k * (3 * k + 1) // 2
        if n == pn or n == pp:
            return -1 if (k % 2 == 1) else 1
        if pn > n:
            return 0
        k += 1


def main():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "EulerPentagonalFranklin.lean"
    lean_sha256 = hashlib.sha256(lean_file.read_text(encoding="utf-8").encode("utf-8")).hexdigest()

    involution_checks = 0
    pentagonal_hits = {}
    for n in range(36):
        parts = dist_parts(n)
        even_c = sum(1 for S in parts if len(S) % 2 == 0)
        odd_c = sum(1 for S in parts if len(S) % 2 == 1)
        expected_sign = pentagonal_sign(n)
        assert even_c - odd_c == expected_sign, f"Mismatch at n={n}: {even_c - odd_c} != {expected_sign}"
        if expected_sign != 0:
            pentagonal_hits[str(n)] = expected_sign
        for S in parts:
            if not is_pentagonal(S):
                T = franklin_step(S)
                assert sum(T) == n and min(T) >= 1
                assert not is_pentagonal(T)
                assert (len(T) % 2) != (len(S) % 2)
                assert franklin_step(T) == S
                involution_checks += 1

    # Verify exact pentagonal numbers up to 35: 0, 1, 2, 5, 7, 12, 15, 22, 26, 35
    expected_hits = {"0": 1, "1": -1, "2": -1, "5": 1, "7": 1, "12": -1, "15": -1, "22": 1, "26": 1, "35": -1}
    assert pentagonal_hits == expected_hits

    out = {
        "all_checks_pass": True,
        "involution_pairs_checked": involution_checks,
        "lean_file": "EulerPentagonalFranklin.lean",
        "lean_sha256": lean_sha256,
        "max_n_verified": 35,
        "pentagonal_hits": pentagonal_hits,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    sys.exit(main())
