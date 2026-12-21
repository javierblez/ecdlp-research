#!/usr/bin/env python3
"""Stdlib verifier for the T-2724 paired Sidon versus random Pollard-rho grid."""
import json
import math
import os
import random
import time

HERE = os.path.dirname(os.path.abspath(__file__))
MASK = (1 << 64) - 1


def splitmix64(state):
    state = (state + 0x9E3779B97F4A7C15) & MASK
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return state, z ^ (z >> 31)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def curve_order(p, a, b):
    n = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


def padd(A, B, p, a):
    if A is None:
        return B
    if B is None:
        return A
    if A[0] == B[0]:
        if (A[1] + B[1]) % p == 0:
            return None
        lam = (3 * A[0] * A[0] + a) * pow(2 * A[1] % p, -1, p) % p
    else:
        lam = (B[1] - A[1]) * pow((B[0] - A[0]) % p, -1, p) % p
    x = (lam * lam - A[0] - B[0]) % p
    y = (lam * (A[0] - x) - A[1]) % p
    return (x, y)


def pmul(k, P, p, a):
    R = None
    while k:
        if k & 1:
            R = padd(R, P, p, a)
        k >>= 1
        if k:
            P = padd(P, P, p, a)
    return R


def on_curve(P, p, a, b):
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def draw_set(r, st):
    seen = {0}
    out = [0]
    while len(out) < 16:
        st, z = splitmix64(st)
        x = 1 + (z % (r - 1))
        if x not in seen:
            seen.add(x)
            out.append(x)
    return st, out


def draw_sidon(r, seed):
    st = seed
    for _ in range(20000):
        st, out = draw_set(r, st)
        if is_sidon(out, r):
            return out
    raise RuntimeError("sidon search failed")


def is_sidon(S, r):
    seen = set()
    for i, x in enumerate(S):
        for j, y in enumerate(S):
            if i == j:
                continue
            d = (x - y) % r
            if d in seen:
                return False
            seen.add(d)
    return True


def secret_of(curve, trial, r):
    st = 0xC0FFEE ^ (curve << 16) ^ trial
    st, z = splitmix64(st)
    return 1 + (z % (r - 1))


def percentile(sorted_vals, q):
    if not sorted_vals:
        raise ValueError("empty")
    idx = q * (len(sorted_vals) - 1)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return sorted_vals[lo]
    w = idx - lo
    return sorted_vals[lo] * (1 - w) + sorted_vals[hi] * w


def main():
    t0 = time.monotonic()
    curves = json.load(open(os.path.join(HERE, "curves.json")))
    rows = open(os.path.join(HERE, "rows.txt")).read().splitlines()
    assert rows[0].startswith("curve")
    assert len(curves) == 20 and len(rows) == 2001
    bits_count = {b: 0 for b in (18, 19, 20, 21, 22)}
    sid_adds = [0] * 20
    rnd_adds = [0] * 20
    rnd_sidon = 0
    checks = 0
    parsed = []
    for line in rows[1:]:
        c, t, arm, adds, k, ok = map(int, line.split())
        parsed.append((c, t, arm, adds, k, ok))
    assert len(parsed) == 2000
    seen = set()
    for ci, curve in enumerate(curves):
        p, a, b, r = curve["p"], curve["a"], curve["b"], curve["r"]
        bits = curve["bits"]
        assert bits in bits_count and p.bit_length() == bits and r.bit_length() == bits
        bits_count[bits] += 1
        assert is_prime(p) and is_prime(r)
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert curve_order(p, a, b) == r
        P = (curve["px"], curve["py"])
        assert on_curve(P, p, a, b)
        assert pmul(r, P, p, a) is None
        sid = draw_sidon(r, 0x51D01600 ^ ((r << 8) & MASK) ^ ci)
        _, rnd = draw_set(r, 0xA11CE016 ^ ((r << 8) & MASK) ^ ci)
        assert is_sidon(sid, r)
        if is_sidon(rnd, r):
            rnd_sidon += 1
        for t in range(50):
            secret = secret_of(ci, t, r)
            Q = pmul(secret, P, p, a)
            for arm in (0, 1):
                key = (ci, t, arm)
                assert key not in seen
                seen.add(key)
    assert all(v == 4 for v in bits_count.values())
    for c, t, arm, adds, k, ok in parsed:
        assert ok == 1 and adds > 0
        curve = curves[c]
        p, a, r = curve["p"], curve["a"], curve["r"]
        P = (curve["px"], curve["py"])
        secret = secret_of(c, t, r)
        assert k == secret
        Q = pmul(secret, P, p, a)
        assert pmul(k, P, p, a) == Q
        checks += 1
        if arm == 0:
            sid_adds[c] += adds
        else:
            rnd_adds[c] += adds
    ratio = sum(sid_adds) / sum(rnd_adds)
    rng = random.Random(2724)
    boots = []
    for _ in range(4000):
        sample = [rng.randrange(20) for _ in range(20)]
        boots.append(sum(sid_adds[i] for i in sample) / sum(rnd_adds[i] for i in sample))
    boots.sort()
    lo = percentile(boots, 0.025)
    hi = percentile(boots, 0.975)
    if ratio <= 0.95 and hi < 0.98:
        verdict = "supports"
    elif ratio >= 0.98 and lo > 0.95:
        verdict = "refutes"
    else:
        verdict = "inconclusive"
    out = {
        "task": "T-2724",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "curves": 20,
        "solves": checks,
        "sidon_adds": sum(sid_adds),
        "random_adds": sum(rnd_adds),
        "ratio": round(ratio, 6),
        "ci95": [round(lo, 6), round(hi, 6)],
        "random_sets_already_sidon": rnd_sidon,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
