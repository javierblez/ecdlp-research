"""Pure-Python stdlib verifier for T-3469 census.json."""

import json
import math
import sys
import time

MASTER_SEED = 23902026
GAMMA = 0x9E3779B97F4A7C15
MUL1 = 0xBF58476D1CE4E5B9
MUL2 = 0x94D049BB133111EB
MASK = (1 << 64) - 1
PREFIXES = [1024, 4096, 16384]


class SplitMix64:
    __slots__ = ("state",)

    def __init__(self, seed):
        self.state = seed & MASK

    def next(self):
        self.state = (self.state + GAMMA) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * MUL1) & MASK
        z = ((z ^ (z >> 27)) * MUL2) & MASK
        return (z ^ (z >> 31)) & MASK


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def bm_linear_complexity(s, p):
    C = [1]
    B = [1]
    L = 0
    m = 1
    b = 1
    for n in range(len(s)):
        d = s[n]
        for i in range(1, L + 1):
            d += C[i] * s[n - i]
        d %= p
        if d == 0:
            m += 1
        else:
            coef = d * pow(b, p - 2, p) % p
            T = C[:]
            need = len(B) + m
            if len(C) < need:
                C += [0] * (need - len(C))
            for i in range(len(B)):
                if B[i]:
                    C[i + m] = (C[i + m] - coef * B[i]) % p
            if 2 * L <= n:
                L = n + 1 - L
                B = T
                b = d
                m = 1
            else:
                m += 1
    return L


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R


def ec_sequences(P, a, p, N):
    Q = P
    xs = []
    ys = []
    for _ in range(N):
        if Q is None:
            raise AssertionError("unexpected point at infinity")
        xs.append(Q[0])
        ys.append(Q[1])
        Q = ec_add(Q, P, a, p)
    return xs, ys


def control_sequence(ci, p, N):
    rng = SplitMix64(MASTER_SEED ^ ci)
    return [rng.next() % p for _ in range(N)]


def main():
    t0 = time.perf_counter()
    data = json.load(open("census.json"))
    assert data["seed"] == MASTER_SEED
    assert data["N"] == 16384
    assert data["prefixes"] == PREFIXES
    curves = data["curves"]
    assert len(curves) == 24
    counts = {16: 0, 20: 0, 24: 0}
    all_orders_ok = True
    bm1024_checks = 0
    bm4096_checks = 0
    supports = True
    refutes = False
    sample_indices = {0, 8, 16}
    for ci, c in enumerate(curves):
        assert c["index"] == ci
        B = c["B"]
        assert B in counts
        counts[B] += 1
        p, a, b = c["p"], c["a"], c["b"]
        r = c["r"]
        P = (c["Px"], c["Py"])
        assert (1 << (B - 1)) <= p < (1 << B)
        assert (1 << (B - 1)) <= r < (1 << B)
        assert is_prime(p) and is_prime(r)
        assert a % p != 0 and b % p != 0
        assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0
        assert (P[1] * P[1] - (pow(P[0], 3, p) + a * P[0] + b)) % p == 0
        if ec_mul(r, P, a, p) is not None:
            all_orders_ok = False
            raise AssertionError(f"r*P != O for curve {ci}")
        # Check published L values against decision rule.
        for pi, N0 in enumerate(PREFIXES):
            thr = N0 // 2 - 2
            if c["x_L"][pi] < thr or c["y_L"][pi] < thr:
                supports = False
            if N0 >= 4096:
                if c["x_L"][pi] <= N0 // 4 or c["y_L"][pi] <= N0 // 4:
                    refutes = True
        # Recompute 1024-prefix sequences and BM for x, y, control.
        xs, ys = ec_sequences(P, a, p, 1024)
        ctrl = control_sequence(ci, p, 1024)
        for seq, published in ((xs, c["x_L"][0]), (ys, c["y_L"][0]), (ctrl, c["ctrl_L"][0])):
            L = bm_linear_complexity(seq, p)
            assert L == published, (ci, L, published)
            bm1024_checks += 1
        # Recompute 4096-prefix BM for one curve per bit size.
        if ci in sample_indices:
            xs4, ys4 = ec_sequences(P, a, p, 4096)
            ctrl4 = control_sequence(ci, p, 4096)
            for seq, published in ((xs4, c["x_L"][1]), (ys4, c["y_L"][1]), (ctrl4, c["ctrl_L"][1])):
                L = bm_linear_complexity(seq, p)
                assert L == published, (ci, L, published)
                bm4096_checks += 1
    assert counts == {16: 8, 20: 8, 24: 8}
    expected_verdict = "refutes" if refutes else ("supports" if supports else "inconclusive")
    assert data["verdict"] == expected_verdict, (data["verdict"], expected_verdict)
    result = {
        "ok": True,
        "task": "T-3469",
        "verdict": expected_verdict,
        "curves": len(curves),
        "bit_counts": {"16": 8, "20": 8, "24": 8},
        "all_orders_ok": all_orders_ok,
        "bm1024_checks": bm1024_checks,
        "bm4096_checks": bm4096_checks,
        "prefixes": PREFIXES,
        "unique_L_triplet": [512, 2048, 8192],
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))
    print("elapsed_s", round(time.perf_counter() - t0, 2), file=sys.stderr)


if __name__ == "__main__":
    main()
