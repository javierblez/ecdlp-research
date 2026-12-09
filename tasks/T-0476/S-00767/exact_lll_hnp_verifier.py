#!/usr/bin/env python3
"""
Exact-integer d-dimensional LLL, unimodular transform, and Babai/Kannan HNP
witness verifier (Task T-0476, Direction D-06).

ZERO floating-point operations in the entire verification and LLL pipeline:
strictly Python `int` and `fractions.Fraction`.
Validates positive HNP witnesses on I-001 (24-bit), I-004 (48-bit), and
I-006 (64-bit, h=4) at both delta = 3/4 and delta = 99/100, and rejects 100%
of adversarial negative witnesses.
"""

from fractions import Fraction
import json
import time


# ============================================================================
# 1. Exact Elliptic Curve Arithmetic (Pure int)
# ============================================================================

def modinv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * modinv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * modinv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    if k < 0:
        if P is None:
            return None
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


# ============================================================================
# 2. Exact Integer Linear Algebra & Rational GSO (ZERO float)
# ============================================================================

def bareiss_det(mat) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(mat)
    A = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n):
        if A[k][k] == 0:
            swap_row = -1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap_row = i
                    break
            if swap_row == -1:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev_piv == 0
                A[i][j] = num // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def mat_mul_int(A, B):
    m = len(A)
    k = len(A[0])
    n = len(B[0])
    return [
        [sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)]
        for i in range(m)
    ]


def dot_frac(u, v) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def exact_round_fraction(q: Fraction) -> int:
    """Exact nearest-integer rounding of a Fraction (half-away-from-zero, zero float)."""
    num, den = q.numerator, q.denominator
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((2 * (-num) + den) // (2 * den))


def exact_gso(B):
    """Exact rational Gram-Schmidt orthogonalization of integer basis rows B."""
    d = len(B)
    n = len(B[0])
    B_star = [[Fraction(0)] * n for _ in range(d)]
    mu = [[Fraction(0)] * d for _ in range(d)]
    norm_sq = [Fraction(0)] * d
    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            if norm_sq[j] == 0:
                raise ValueError("Linearly dependent basis rows")
            mu[i][j] = dot_frac(v, B_star[j]) / norm_sq[j]
            v = [v[t] - mu[i][j] * B_star[j][t] for t in range(n)]
        mu[i][i] = Fraction(1)
        B_star[i] = v
        norm_sq[i] = dot_frac(v, v)
    return B_star, mu, norm_sq


def exact_lll_with_transform(B_orig, delta: Fraction = Fraction(99, 100)):
    """Exact-integer LLL reduction returning (B_red, U) with B_red = U * B_orig and |det U| = 1."""
    d = len(B_orig)
    B = [list(row) for row in B_orig]
    U = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    _, mu, norm_sq = exact_gso(B)
    k = 1
    while k < d:
        # Size-reduce row k against j = k-1 .. 0
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = exact_round_fraction(mu[k][j])
                if q != 0:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(len(B[k]))]
                    U[k] = [U[k][t] - q * U[j][t] for t in range(d)]
                    _, mu, norm_sq = exact_gso(B)
        # Lovasz condition
        if norm_sq[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm_sq[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            U[k], U[k - 1] = U[k - 1], U[k]
            _, mu, norm_sq = exact_gso(B)
            k = max(k - 1, 1)
    return B, U


def babai_nearest_plane(B_red, target):
    """Exact rational Babai nearest-plane vector in lattice(B_red) close to `target`."""
    d = len(B_red)
    B_star, _, norm_sq = exact_gso(B_red)
    w = [Fraction(x) for x in target]
    c = [0] * d
    for i in range(d - 1, -1, -1):
        coeff = exact_round_fraction(dot_frac(w, B_star[i]) / norm_sq[i])
        c[i] = coeff
        w = [w[t] - coeff * B_red[i][t] for t in range(len(w))]
    closest = [sum(c[i] * B_red[i][t] for i in range(d)) for t in range(len(target))]
    return closest, c


# ============================================================================
# 3. Standalone Zero-Float Certificate Verifier
# ============================================================================

def verify_hnp_certificate(cert: dict):
    """
    Independently verify a d-dimensional LLL + HNP witness certificate using
    strictly exact int / Fraction arithmetic (zero float).

    Returns (ok: bool, reason: str).
    """
    B_orig = cert["B_orig"]
    B_red = cert["B_red"]
    U = cert["U"]
    delta = Fraction(cert["delta_num"], cert["delta_den"])
    curve = cert["curve"]
    P = cert["P"]
    Q = cert["Q"]
    n_order = cert["n"]
    d_cand = cert["d_scalar"]

    # Check 1: Unimodularity |det U| = 1 via exact Bareiss determinant
    det_u = bareiss_det(U)
    if abs(det_u) != 1:
        return False, f"non_unimodular: det(U)={det_u}"

    # Check 2: Exact basis transformation B_red == U * B_orig
    if mat_mul_int(U, B_orig) != B_red:
        return False, "transform_mismatch: U * B_orig != B_red"

    # Check 3: Exact rational GSO size-reduction |mu_{i,j}| <= 1/2
    d = len(B_red)
    try:
        _, mu, norm_sq = exact_gso(B_red)
    except ValueError as exc:
        return False, f"gso_failed: {exc}"

    half = Fraction(1, 2)
    for i in range(d):
        for j in range(i):
            if abs(mu[i][j]) > half:
                return False, f"size_reduction_failed: |mu[{i}][{j}]|={abs(mu[i][j])} > 1/2"

    # Check 4: Exact Lovasz condition at rational delta
    for k in range(1, d):
        lhs = norm_sq[k]
        rhs = (delta - mu[k][k - 1] * mu[k][k - 1]) * norm_sq[k - 1]
        if lhs < rhs:
            return False, f"lovasz_failed: k={k}"

    # Check 5: Exact EC discrete log verification [d_scalar]P == Q and 0 <= d_scalar < n
    if not (0 <= d_cand < n_order):
        return False, "scalar_out_of_range"
    if ec_mul(d_cand, P, curve["a"], curve["p"]) != Q:
        return False, "ec_dlog_failed: [d]P != Q"

    return True, "ok"


# ============================================================================
# 4. Deterministic Positive & Adversarial Negative Validation Suite
# ============================================================================

def build_kannan_hnp_witness(inst, d_secret: int, m: int, l_bits: int, delta: Fraction, seed_offset: int):
    """Build a deterministic Kannan-embedding HNP lattice and exact LLL certificate."""
    p = inst["p"]
    a = inst["a"]
    n = inst["n"]
    P = inst["P"]
    Q = ec_mul(d_secret, P, a, p)
    assert Q is not None

    W = 1 << l_bits
    B_bound = n >> l_bits
    assert B_bound >= 2

    # Deterministic pseudo-random multipliers t_i (pure integer LCG, zero float)
    state = (0x9E3779B97F4A7C15 ^ (seed_offset * 0xBF58476D1CE4E5B9)) & ((1 << 64) - 1)
    ts = []
    a_centered = []
    for _ in range(m):
        state = (6364136223846793005 * state + 1442695040888963407) & ((1 << 64) - 1)
        t_i = (state % (n - 2)) + 1
        val = (t_i * d_secret) % n
        # Leak top l_bits: e_i = val mod B_bound in [0, B_bound - 1]
        e_i = val % B_bound
        a_i = (val - e_i) % n
        a_c = (a_i + (B_bound // 2)) % n
        ts.append(t_i)
        a_centered.append(a_c)

    # Build (m + 2) x (m + 2) integer Kannan embedding basis
    dim = m + 2
    B_orig = [[0] * dim for _ in range(dim)]
    for i in range(m):
        B_orig[i][i] = W * n
    for i in range(m):
        B_orig[m][i] = W * ts[i]
    B_orig[m][m] = 1
    for i in range(m):
        B_orig[m + 1][i] = W * a_centered[i]
    B_orig[m + 1][m + 1] = n

    B_red, U = exact_lll_with_transform(B_orig, delta=delta)

    # Extract scalar from Kannan short row with col m+1 == +-n
    d_found = None
    for row in B_red:
        if abs(row[m + 1]) == n:
            cand = (row[m] if row[m + 1] == -n else -row[m]) % n
            if ec_mul(cand, P, a, p) == Q:
                d_found = cand
                break
    assert d_found == d_secret, "Kannan LLL failed to recover d_secret"

    # Also test exact Babai nearest-plane on the (m + 1) x (m + 1) HNP sublattice
    B_sub = [row[: m + 1] for row in B_orig[: m + 1]]
    B_sub_red, _ = exact_lll_with_transform(B_sub, delta=delta)
    target = [W * a_c for a_c in a_centered] + [0]
    closest, _ = babai_nearest_plane(B_sub_red, target)
    d_babai = closest[m] % n
    assert d_babai == d_secret, "Babai nearest-plane failed to recover d_secret"

    return {
        "instance": inst["id"],
        "dim": dim,
        "B_orig": B_orig,
        "B_red": B_red,
        "U": U,
        "delta_num": delta.numerator,
        "delta_den": delta.denominator,
        "curve": {"p": p, "a": a, "b": inst["b"]},
        "P": P,
        "Q": Q,
        "n": n,
        "d_scalar": d_found,
        "babai_verified": (d_babai == d_secret),
    }


def main():
    t0 = time.time()

    # Exact public desk instances I-001 (24b), I-004 (48b), I-006 (64b, h=4)
    instances = [
        {
            "id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049,
            "P": (652033, 2706993), "n": 16411033,
            "d_secret": 10421855, "m": 5, "l_bits": 10,
        },
        {
            "id": "I-004", "p": 162565009918319, "a": 51543341338057, "b": 3593586202510,
            "P": (55781383506107, 38461373721516), "n": 162565010571311,
            "d_secret": 98765432101234, "m": 6, "l_bits": 14,
        },
        {
            "id": "I-006", "p": 12620201406972129989, "a": 12219958521592574080, "b": 1278488562713691084,
            "P": (6671379121773678327, 5722309271444333696), "n": 3155050351689503713,
            "d_secret": 1234567890123456789, "m": 6, "l_bits": 18,
        },
    ]

    pos_passed = 0
    pos_total = 0
    neg_rejected = 0
    neg_total = 0
    babai_passed = 0

    for idx, inst in enumerate(instances):
        # Verify base point order [n]P = O
        assert ec_mul(inst["n"], inst["P"], inst["a"], inst["p"]) is None

        # Positive witnesses at both delta = 3/4 and delta = 99/100
        for d_idx, delta in enumerate((Fraction(3, 4), Fraction(99, 100))):
            cert = build_kannan_hnp_witness(
                inst, inst["d_secret"], inst["m"], inst["l_bits"], delta, seed_offset=10 * idx + d_idx + 1
            )
            ok, reason = verify_hnp_certificate(cert)
            pos_total += 1
            if ok:
                pos_passed += 1
            else:
                raise AssertionError(f"Valid witness rejected on {inst['id']}: {reason}")
            if cert["babai_verified"]:
                babai_passed += 1

            # Adversarial negative witnesses on delta = 99/100
            if delta == Fraction(99, 100):
                # 1. Non-unimodular U (det = 2)
                c1 = dict(cert)
                c1["U"] = [list(r) for r in cert["U"]]
                c1["U"][0] = [2 * x for x in c1["U"][0]]
                c1["B_red"] = mat_mul_int(c1["U"], c1["B_orig"])
                ok1, r1 = verify_hnp_certificate(c1)
                neg_total += 1
                assert not ok1 and r1.startswith("non_unimodular")
                neg_rejected += 1

                # 2. Basis transform mismatch
                c2 = dict(cert)
                c2["B_red"] = [list(r) for r in cert["B_red"]]
                c2["B_red"][0][0] += 1
                ok2, r2 = verify_hnp_certificate(c2)
                neg_total += 1
                assert not ok2 and r2.startswith("transform_mismatch")
                neg_rejected += 1

                # 3. Size-reduction violation (add row 0 to row 1 in both U and B_red)
                c3 = dict(cert)
                c3["U"] = [list(r) for r in cert["U"]]
                c3["B_red"] = [list(r) for r in cert["B_red"]]
                c3["U"][1] = [c3["U"][1][t] + c3["U"][0][t] for t in range(len(c3["U"]))]
                c3["B_red"][1] = [c3["B_red"][1][t] + c3["B_red"][0][t] for t in range(len(c3["B_red"][1]))]
                ok3, r3 = verify_hnp_certificate(c3)
                neg_total += 1
                assert not ok3 and r3.startswith("size_reduction_failed")
                neg_rejected += 1

                # 4. Pure Lovasz-violating swap (size-reduced, unimodular, exact transform, but fails Lovasz)
                c4 = dict(cert)
                c4["U"] = [list(r) for r in cert["U"]]
                c4["B_red"] = [list(r) for r in cert["B_red"]]
                # Swap rows 0 and 1, then size-reduce the entire basis WITHOUT swapping back
                c4["U"][0], c4["U"][1] = c4["U"][1], c4["U"][0]
                c4["B_red"][0], c4["B_red"][1] = c4["B_red"][1], c4["B_red"][0]
                d_len = len(c4["B_red"])
                for ii in range(1, d_len):
                    _, mu_tmp, _ = exact_gso(c4["B_red"])
                    for jj in range(ii - 1, -1, -1):
                        if abs(mu_tmp[ii][jj]) > Fraction(1, 2):
                            qq = exact_round_fraction(mu_tmp[ii][jj])
                            if qq != 0:
                                c4["B_red"][ii] = [c4["B_red"][ii][t] - qq * c4["B_red"][jj][t] for t in range(d_len)]
                                c4["U"][ii] = [c4["U"][ii][t] - qq * c4["U"][jj][t] for t in range(d_len)]
                                _, mu_tmp, _ = exact_gso(c4["B_red"])
                ok4, r4 = verify_hnp_certificate(c4)
                neg_total += 1
                assert not ok4 and r4.startswith("lovasz_failed"), f"Expected lovasz_failed, got {r4}"
                neg_rejected += 1

                # 5. Sign-flipped scalar (-d mod n)
                c5 = dict(cert)
                c5["d_scalar"] = (-cert["d_scalar"]) % inst["n"]
                ok5, r5 = verify_hnp_certificate(c5)
                neg_total += 1
                assert not ok5 and r5.startswith("ec_dlog_failed")
                neg_rejected += 1

    elapsed = round(time.time() - t0, 3)
    print(f"T-0476 Exact-Integer LLL & HNP Witness Verifier ({elapsed}s, zero float)")
    print(f"  Positive witnesses (I-001, I-004, I-006; delta in {{3/4, 99/100}}): {pos_passed}/{pos_total} accepted")
    print(f"  Exact Babai nearest-plane cross-checks: {babai_passed}/{pos_total} verified")
    print(f"  Adversarial negative witnesses: {neg_rejected}/{neg_total} rejected")

    out = {
        "ok": pos_passed == pos_total == 6 and neg_rejected == neg_total == 15 and babai_passed == 6,
        "positive_passed": pos_passed,
        "positive_total": pos_total,
        "babai_verified": babai_passed,
        "negative_rejected": neg_rejected,
        "negative_total": neg_total,
        "zero_float_core": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
