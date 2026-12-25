#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8780 (ECDLP.R412J0.H2):
p^12 - 1 cyclotomic split, lambda addition-chain identities, and exact
F_{p^12} exponent evaluation via Frobenius maps + (lambda0, lambda1,
lambda2) versus direct powering on 50 cyclotomic elements.

Uses the small BN field from u=169: p=29540757559, r=29540586193,
xi=1+6i, Fp2=Fp[i]/(i^2+1), Fp6=Fp2[v]/(v^3-xi), Fp12=Fp6[w]/(w^2-v).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

U = 169
P = 29540757559
R = 29540586193
XI = (1, 6)
TRIALS = 50
SEED = 8780

# Fp2 arithmetic
F2Z = (0, 0)
F2O = (1, 0)


def f2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def f2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def f2_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def f2_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    return ((a0 * b0 - a1 * b1) % P, (a0 * b1 + a1 * b0) % P)


def f2_sq(a):
    a0, a1 = a
    return ((a0 * a0 - a1 * a1) % P, (2 * a0 * a1) % P)


def f2_inv(a):
    a0, a1 = a
    d = pow((a0 * a0 + a1 * a1) % P, -1, P)
    return (a0 * d % P, (-a1) * d % P)


# Fp6 = Fp2[v]/(v^3 - XI)
F6Z = (F2Z, F2Z, F2Z)
F6O = (F2O, F2Z, F2Z)


def f6_add(a, b):
    return (f2_add(a[0], b[0]), f2_add(a[1], b[1]), f2_add(a[2], b[2]))


def f6_sub(a, b):
    return (f2_sub(a[0], b[0]), f2_sub(a[1], b[1]), f2_sub(a[2], b[2]))


def f6_neg(a):
    return (f2_neg(a[0]), f2_neg(a[1]), f2_neg(a[2]))


def f6_mul(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    c0 = f2_add(f2_mul(a0, b0),
                f2_mul(XI, f2_add(f2_mul(a1, b2), f2_mul(a2, b1))))
    c1 = f2_add(f2_add(f2_mul(a0, b1), f2_mul(a1, b0)),
                f2_mul(XI, f2_mul(a2, b2)))
    c2 = f2_add(f2_add(f2_mul(a0, b2), f2_mul(a1, b1)),
                f2_mul(a2, b0))
    return (c0, c1, c2)


def f6_mul_v(a):
    a0, a1, a2 = a
    return (f2_mul(XI, a2), a0, a1)


def f6_inv(a):
    a0, a1, a2 = a
    c0 = f2_sub(f2_sq(a0), f2_mul(XI, f2_mul(a1, a2)))
    c1 = f2_sub(f2_mul(XI, f2_sq(a2)), f2_mul(a0, a1))
    c2 = f2_sub(f2_sq(a1), f2_mul(a0, a2))
    norm = f2_add(f2_mul(a0, c0),
                  f2_mul(XI, f2_add(f2_mul(a1, c2), f2_mul(a2, c1))))
    invn = f2_inv(norm)
    return (f2_mul(c0, invn), f2_mul(c1, invn), f2_mul(c2, invn))


# Fp12 = Fp6[w]/(w^2 - v)
F12_ZERO = (F6Z, F6Z)
F12_ONE = (F6O, F6Z)


def f12_add(a, b):
    return (f6_add(a[0], b[0]), f6_add(a[1], b[1]))


def f12_sub(a, b):
    return (f6_sub(a[0], b[0]), f6_sub(a[1], b[1]))


def f12_neg(a):
    return (f6_neg(a[0]), f6_neg(a[1]))


def f12_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    c0 = f6_add(f6_mul(a0, b0), f6_mul_v(f6_mul(a1, b1)))
    c1 = f6_add(f6_mul(a0, b1), f6_mul(a1, b0))
    return (c0, c1)


def f12_inv(a):
    a0, a1 = a
    den = f6_sub(f6_mul(a0, a0), f6_mul_v(f6_mul(a1, a1)))
    invden = f6_inv(den)
    return (f6_mul(a0, invden), f6_neg(f6_mul(a1, invden)))


def f12_pow(a, e):
    r = F12_ONE
    base = a
    n = e
    while n:
        if n & 1:
            r = f12_mul(r, base)
        base = f12_mul(base, base)
        n >>= 1
    return r


def f12_pow_signed(a, e):
    if e >= 0:
        return f12_pow(a, e)
    return f12_inv(f12_pow(a, -e))


def main():
    t0 = time.perf_counter()
    violations = 0
    lam2 = 6 * U * U + 1
    lam1 = -36 * U**3 - 18 * U**2 - 12 * U + 1
    lam0 = -36 * U**3 - 30 * U**2 - 18 * U - 2
    p = P
    r = R
    cyclotomic_split_ok = (
        p**12 - 1 == (p**6 - 1) * (p**2 + 1) * (p**4 - p**2 + 1)
    )
    hard_part_ok = (
        p**4 - p**2 + 1 == r * (lam0 + lam1 * p + lam2 * p**2 + p**3)
    )
    lam1_chain_ok = lam1 == -6 * U * lam2 - 18 * U**2 - 6 * U + 1
    lam0_chain_ok = lam0 == lam1 - 2 * lam2 - 6 * U - 1
    if not (cyclotomic_split_ok and hard_part_ok
            and lam1_chain_ok and lam0_chain_ok):
        violations += 1

    phi12 = p**4 - p**2 + 1
    e = phi12 // r
    e_chain_ok = e == lam0 + lam1 * p + lam2 * p**2 + p**3
    if not e_chain_ok:
        violations += 1

    rng = random.Random(SEED)

    def rand_f2():
        return (rng.randrange(P), rng.randrange(P))

    def rand_f6():
        return (rand_f2(), rand_f2(), rand_f2())

    def rand_f12():
        return (rand_f6(), rand_f6())

    cofactor = (p**12 - 1) // phi12
    tower_inv_ok = False
    compare_ok = 0
    cyclotomic_ok = 0

    for i in range(TRIALS):
        while True:
            g = rand_f12()
            if g != F12_ZERO:
                break
        f = f12_pow(g, cofactor)
        if f == F12_ONE:
            continue
        if i == 0:
            tower_inv_ok = f12_mul(g, f12_inv(g)) == F12_ONE
        if f12_pow(f, phi12) == F12_ONE:
            cyclotomic_ok += 1
        direct = f12_pow(f, e)
        f1 = f12_pow(f, p)
        f2 = f12_pow(f1, p)
        f3 = f12_pow(f2, p)
        term0 = f12_pow_signed(f, lam0)
        term1 = f12_pow_signed(f1, lam1)
        term2 = f12_pow_signed(f2, lam2)
        combined = f12_mul(f12_mul(term0, term1), f12_mul(term2, f3))
        if combined == direct:
            compare_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8780",
        "theorem": "ECDLP.R412J0.H2",
        "u": U,
        "p_hex": hex(P),
        "r_hex": hex(R),
        "residue_degree": 12,
        "trials": TRIALS,
        "cyclotomic_split_ok": cyclotomic_split_ok,
        "hard_part_int_identity_ok": hard_part_ok,
        "lam1_addition_chain_ok": lam1_chain_ok,
        "lam0_addition_chain_ok": lam0_chain_ok,
        "exponent_chain_equality_ok": e_chain_ok,
        "tower_inverse_sample_ok": tower_inv_ok,
        "cyclotomic_elements_verified": cyclotomic_ok,
        "frobenius_vs_direct_match_ok": compare_ok,
        "seed": SEED,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and cyclotomic_split_ok and hard_part_ok
            and lam1_chain_ok and lam0_chain_ok and e_chain_ok
            and tower_inv_ok and cyclotomic_ok == TRIALS
            and compare_ok == TRIALS
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8780 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
