#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for MultivariateSumcheck.lean (Library #43)."""
import itertools
import json
import time


def mle_eval(f_table, x, p):
    n = len(x)
    total = 0
    for bits in itertools.product((0, 1), repeat=n):
        eq = 1
        for bi, xi in zip(bits, x):
            eq = (eq * (xi if bi else (1 - xi))) % p
        total = (total + f_table[bits] * eq) % p
    return total


def check_mle_and_zerocheck():
    # Exhaustive check over F_7, n = 3 (|F|^n = 343) for MLE agreement, folding, Schwartz-Zippel, & ZeroCheck!
    p = 7
    n = 3
    # Nonzero table f on {0,1}^3
    f = {b: (b[0] * 2 + b[1] * 3 + b[2] * 5 + 1) % p for b in itertools.product((0, 1), repeat=n)}
    for b in itertools.product((0, 1), repeat=n):
        assert mle_eval(f, b, p) == f[b]
    # Check folding identity across all points in F_7^3
    zeros = 0
    f0 = {b: f[(0,) + b] for b in itertools.product((0, 1), repeat=n - 1)}
    f1 = {b: f[(1,) + b] for b in itertools.product((0, 1), repeat=n - 1)}
    for x in itertools.product(range(p), repeat=n):
        v = mle_eval(f, x, p)
        v_fold = ((1 - x[0]) * mle_eval(f0, x[1:], p) + x[0] * mle_eval(f1, x[1:], p)) % p
        assert v == v_fold
        if v == 0:
            zeros += 1
    assert zeros <= n * (p ** (n - 1))
    # ZeroCheck completeness on zero table
    f_zero = {b: 0 for b in itertools.product((0, 1), repeat=n)}
    for x in itertools.product(range(p), repeat=n):
        assert mle_eval(f_zero, x, p) == 0
    return {"p": p, "n": n, "mle_roots": zeros, "sz_bound": n * (p ** (n - 1)), "passed": True}


def check_sumcheck_f5_exhaustive():
    # Exhaustive n = 3, degree d = 2 polynomial P(x0, x1, x2) = x0^2 + 2*x0*x1 + 3*x1^2 + x2^2 + 1 over F_5
    p = 5
    n = 3
    d = 2

    def P(x0, x1, x2):
        return (x0 * x0 + 2 * x0 * x1 + 3 * x1 * x1 + x2 * x2 + 1) % p

    true_sum = sum(P(b0, b1, b2) for b0, b1, b2 in itertools.product((0, 1), repeat=n)) % p

    # Honest round polynomials:
    # g0(X) = sum_{b1,b2 in {0,1}} P(X, b1, b2)
    def g0_eval(x):
        return sum(P(x, b1, b2) for b1, b2 in itertools.product((0, 1), repeat=2)) % p

    def g1_eval(r0, x):
        return sum(P(r0, x, b2) for b2 in (0, 1)) % p

    def g2_eval(r0, r1, x):
        return P(r0, r1, x)

    # 1. Verify honest completeness across ALL 5^3 = 125 challenges!
    for r0, r1, r2 in itertools.product(range(p), repeat=n):
        assert (g0_eval(0) + g0_eval(1)) % p == true_sum
        assert (g1_eval(r0, 0) + g1_eval(r0, 1)) % p == g0_eval(r0)
        assert (g2_eval(r0, r1, 0) + g2_eval(r0, r1, 1)) % p == g1_eval(r0, r1)
        assert g2_eval(r0, r1, r2) == P(r0, r1, r2)

    # 2. Construct an optimal cheating prover for false claim H = (true_sum + 1) mod p!
    # At round 0, pick degree-2 poly q0 with q0(0)+q0(1) = H agreeing with g0 at 2 points (r0 = 2, 3)!
    # Delta0(X) = c * (X - 2)*(X - 3): Delta0(0) + Delta0(1) = c*(6 + 2) = 8c ≡ 3c mod 5 -> choose c = 2 so 3c ≡ 1!
    H_false = (true_sum + 1) % p
    c0 = (1 * pow(3, -1, p)) % p  # 2

    def q0_eval(x):
        return (g0_eval(x) + c0 * (x - 2) * (x - 3)) % p

    assert (q0_eval(0) + q0_eval(1)) % p == H_false

    # At round 1, if r0 is unlucky (q0(r0) != g0(r0)), cheat with degree-2 poly agreeing at 2 points (r1 = 2, 3)
    def q1_eval(r0, x):
        err = (q0_eval(r0) - g0_eval(r0)) % p
        if err == 0:
            return g1_eval(r0, x)
        c1 = (err * pow(3, -1, p)) % p
        return (g1_eval(r0, x) + c1 * (x - 2) * (x - 3)) % p

    def q2_eval(r0, r1, x):
        err = (q1_eval(r0, r1) - g1_eval(r0, r1)) % p
        if err == 0:
            return g2_eval(r0, r1, x)
        c2 = (err * pow(3, -1, p)) % p
        return (g2_eval(r0, r1, x) + c2 * (x - 2) * (x - 3)) % p

    cheat_accepts = 0
    for r0, r1, r2 in itertools.product(range(p), repeat=n):
        ok0 = (q0_eval(0) + q0_eval(1)) % p == H_false
        ok1 = (q1_eval(r0, 0) + q1_eval(r0, 1)) % p == q0_eval(r0)
        ok2 = (q2_eval(r0, r1, 0) + q2_eval(r0, r1, 1)) % p == q1_eval(r0, r1)
        ok3 = q2_eval(r0, r1, r2) == P(r0, r1, r2)
        if ok0 and ok1 and ok2 and ok3:
            cheat_accepts += 1
    lfkn_bound = n * d * (p ** (n - 1))  # 3 * 2 * 25 = 150 (note exact tight union bound is 125 - 3^3 = 98 <= 150)
    assert cheat_accepts <= lfkn_bound
    return {
        "p": p,
        "n": n,
        "d": d,
        "cheat_accepts": cheat_accepts,
        "total_challenges": p**n,
        "lfkn_bound": lfkn_bound,
        "passed": True,
    }


def check_ec_mle_commitment_binding():
    # Live secp256k1 1-var MLE commitment DLOG extraction check!
    p = 2**256 - 2**32 - 977
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

    def ec_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def ec_mul(k, P):
        R, A = None, P
        k %= r
        while k > 0:
            if k & 1:
                R = ec_add(R, A)
            A = ec_add(A, A)
            k >>= 1
        return R

    G = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    s_secret = 0x51C5B7A9E3D1F02468ACE13579BDF0123456789ABCDEF % r
    H = ec_mul(s_secret, G)
    # Construct colliding tables f1 != f2: f1(0)+s*f1(1) == f2(0)+s*f2(1) mod r
    f1 = (111111, 222222)
    f2_1 = 999999
    f2_0 = (f1[0] + s_secret * (f1[1] - f2_1)) % r
    f2 = (f2_0, f2_1)
    C1 = ec_add(ec_mul(f1[0], G), ec_mul(f1[1], H))
    C2 = ec_add(ec_mul(f2[0], G), ec_mul(f2[1], H))
    assert C1 == C2
    s_extracted = (-(f1[0] - f2[0]) * pow(f1[1] - f2[1], -1, r)) % r
    assert s_extracted == s_secret
    return {"secp256k1_dlog_extracted": True, "passed": True}


def main():
    t0 = time.perf_counter()
    r_mle = check_mle_and_zerocheck()
    r_sc = check_sumcheck_f5_exhaustive()
    r_ec = check_ec_mle_commitment_binding()
    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "mle_zerocheck": r_mle,
        "sumcheck_f5": r_sc,
        "ec_mle_binding": r_ec,
        "elapsed_s": elapsed,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
    }))


if __name__ == "__main__":
    main()
