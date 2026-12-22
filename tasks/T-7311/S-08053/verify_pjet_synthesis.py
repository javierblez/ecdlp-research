#!/usr/bin/env python3
"""Pure-Python stdlib verification for T-7311 (Buium-pJet.3).

Across 10 deterministic non-anomalous prime-order general short Weierstrass
curves E/F_p: y^2 = x^3 + a x + b (a != 0, b != 0, p in [2^14, 2^17],
gcd(p, r) = 1, 100 random targets Q = [k]P per curve, seed 96103), evaluate
the order-2 p-jet formal-log fiber-offset decomposition over Z/p^3Z.
"""

import json
import math
import random

SEED = 96103
NUM_CURVES = 10
TARGETS_PER_CURVE = 100
BASE_BITS_LO = 14
BASE_BITS_HI = 17
PRECISION_K = 48  # internal p-adic precision, reduced mod p^3 for all tests


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def first_primes(lo, count):
    out = []
    n = max(2, lo)
    while len(out) < count:
        if is_prime(n):
            out.append(n)
        n += 1
    return out


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        raise ValueError("not a quadratic residue")
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i == m:
                raise ValueError("Tonelli-Shanks failure")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def curve_points_count(p, a, b, qr):
    count = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
        elif rhs in qr:
            count += 2
    return count


def find_generator(p, a, b, qr):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            # y = 0 would give a 2-torsion point; cannot exist for odd prime r.
            continue
        if rhs in qr:
            y = tonelli_shanks(rhs, p)
            if (y * y) % p != rhs:
                raise RuntimeError("sqrt failure")
            return (x, y % p)
    raise RuntimeError("no point found")


def field_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def field_mul(k, P, p, a):
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = field_add(R, R, p, a)
        if bit == "1":
            R = field_add(R, P, p, a)
    return R


def hensel_sqrt(v, root, p, K):
    y = root % p
    e = 1
    while e < K:
        ne = min(K, 2 * e)
        M = p ** ne
        y %= M
        corr = ((y * y - v) % M) * pow((2 * y) % M, -1, M) % M
        y = (y - corr) % M
        e = ne
    return y


# Jacobian point (X, Y, Z, k) modulo p^k: x = X/Z^2, y = Y/Z^3.
# None denotes the point at infinity exactly.

def normalize(P, p, pow_table):
    # Jacobian scaling (X, Y, Z) -> (lambda^2 X, lambda^3 Y, lambda Z)
    # preserves the represented point.  If a common factor lambda = p^r
    # occurs, divide with the Jacobian weights and track precision loss.
    X, Y, Z, k = P
    r = 0
    while 3 * (r + 1) < k:
        rp = r + 1
        M1 = pow_table[rp]
        M2 = pow_table[2 * rp]
        M3 = pow_table[3 * rp]
        if X % M2 == 0 and Y % M3 == 0 and Z % M1 == 0:
            r = rp
        else:
            break
    if r > 0:
        pr1 = pow_table[r]
        pr2 = pow_table[2 * r]
        pr3 = pow_table[3 * r]
        X //= pr2
        Y //= pr3
        Z //= pr1
        k -= 3 * r
        M = pow_table[k]
        X %= M
        Y %= M
        Z %= M
    return (X, Y, Z, k)


def jac_double(P, a, p, pow_table):
    if P is None:
        return None
    X, Y, Z, k = P
    M = pow_table[k]
    A = (X * X) % M
    B = (Y * Y) % M
    C = (B * B) % M
    t0 = (X + B) % M
    D = (2 * (t0 * t0 - A - C)) % M
    Z2 = (Z * Z) % M
    E = (3 * A + a * Z2 * Z2) % M
    F = (E * E) % M
    X3 = (F - 2 * D) % M
    Y3 = (E * (D - X3) - 8 * C) % M
    Z3 = (2 * Y * Z) % M
    return normalize((X3, Y3, Z3, k), p, pow_table)


def jac_add(P, Q, a, p, pow_table):
    if P is None:
        return Q
    if Q is None:
        return P
    k = min(P[3], Q[3])
    M = pow_table[k]
    X1, Y1, Z1, _ = P
    X2, Y2, Z2, _ = Q
    X1 %= M; Y1 %= M; Z1 %= M
    X2 %= M; Y2 %= M; Z2 %= M
    Z1sq = (Z1 * Z1) % M
    Z2sq = (Z2 * Z2) % M
    U1 = (X1 * Z2sq) % M
    U2 = (X2 * Z1sq) % M
    S1 = (Y1 * Z2 * Z2sq) % M
    S2 = (Y2 * Z1 * Z1sq) % M
    H = (U2 - U1) % M
    R = (S2 - S1) % M
    Hsq = (H * H) % M
    Hcu = (Hsq * H) % M
    U1Hsq = (U1 * Hsq) % M
    X3 = (R * R - Hcu - 2 * U1Hsq) % M
    Y3 = (R * (U1Hsq - X3) - S1 * Hcu) % M
    Z3 = (H * Z1 * Z2) % M
    return normalize((X3, Y3, Z3, k), p, pow_table)


def jac_neg(P, p, pow_table):
    if P is None:
        return None
    X, Y, Z, k = P
    return normalize((X, (-Y) % pow_table[k], Z, k), p, pow_table)


def jac_mul(n, P, a, p, pow_table):
    if n == 0 or P is None:
        return None
    if n < 0:
        P = jac_neg(P, p, pow_table)
        n = -n
    R = None
    for bit in bin(n)[2:]:
        if R is not None:
            R = jac_double(R, a, p, pow_table)
        if bit == "1":
            R = jac_add(R, P, a, p, pow_table)
    return R


def minimal_hensel_lift(x0, y0, a, b, p, K):
    v = x0 * x0 * x0 + a * x0 + b
    Y = hensel_sqrt(v, y0, p, K)
    # Verify the lifted point lies on y^2 = x^3 + a x + b mod p^K.
    M = p ** K
    if (Y * Y - v) % M != 0:
        raise RuntimeError("Hensel lift failed")
    return (x0 % M, Y % M, 1, K)


def formal_log_psi(P, p):
    """Return (psi mod p^2, indeterminate_flag) for P in E_1(Z/p^3Z).

    In homogeneous coordinates derived from Jacobian (X:Y:Z):
      (X_h:Y_h:Z_h) = (X*Z : Y : Z^3), affine x=X/Z^2, y=Y/Z^3,
    so the formal parameter is t = -x/y = -X_h/Y_h = -X*Z/Y and
    psi = t/p mod p^2.  Indeterminacy occurs only if Y == 0 mod p.
    """
    M = p ** 3
    if P is None:
        return 0, False
    X, Y, Z, k = P
    if k < 3:
        raise RuntimeError("insufficient p-adic precision")
    x = X % M
    y = Y % M
    z = Z % M
    if y % p == 0:
        return 0, True
    invY = pow(y, -1, M)
    t = (-x * z * invY) % M
    # t should be divisible by p for any point in E_1.
    if t % p != 0:
        # Not in the formal kernel; report indeterminate for psi.
        return 0, True
    psi = (t // p) % (p * p)
    return psi, False


def formal_t(P, p):
    """Return (t = -x/y = -X*Z/Y mod p^3, indeterminate_flag) for P in E_1."""
    M = p ** 3
    if P is None:
        return 0, False
    X, Y, Z, k = P
    if k < 3:
        raise RuntimeError("insufficient p-adic precision")
    y = Y % M
    if y % p == 0:
        return 0, True
    t = (-X * Z * pow(y, -1, M)) % M
    if t % p != 0:
        return 0, True
    return t, False


def formal_log_psi1(P, p):
    psi, ind = formal_log_psi(P, p)
    return psi % p, ind


def delta_p_mod(x, p, power):
    """delta_p(x) = (x - x^p)/p mod p^power, given x mod p^(power+1)."""
    M = p ** (power + 1)
    xr = x % M
    num = (xr - pow(xr, p, M)) % M
    if num % p != 0:
        raise RuntimeError("delta_p numerator not divisible by p")
    return (num // p) % (p ** power)


def delta_p_squared_mod_p(x, p):
    """delta_p(delta_p(x)) mod p, using x's mod-p^3 representative."""
    y = delta_p_mod(x, p, 2)  # mod p^2
    return delta_p_mod(y, p, 1)  # mod p


def pearson(xs, ys):
    n = len(xs)
    if n == 0:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    if dx == 0 or dy == 0:
        return 0.0
    return num / math.sqrt(dx * dy)


def curve_generate(rng, primes):
    curves = []
    for p in primes:
        qr = set((y * y) % p for y in range(p))
        while True:
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = curve_points_count(p, a, b, qr)
            if r == p:
                continue  # exclude anomalous curves
            if is_prime(r) and math.gcd(p, r) == 1:
                P0 = find_generator(p, a, b, qr)
                curves.append((p, a, b, r, P0))
                break
    return curves


def main():
    rng = random.Random(SEED)
    primes = first_primes(1 << BASE_BITS_LO, NUM_CURVES)
    for p in primes:
        if not ((1 << BASE_BITS_LO) <= p <= (1 << BASE_BITS_HI)):
            raise RuntimeError("prime out of requested range")
    curves = curve_generate(rng, primes)

    total_instances = 0
    canonical_zero_ok = 0
    canonical_indeterminate = 0
    fiber_equal_ok = 0
    ratio1_defined = 0
    ratio2_defined = 0
    ratio1_values = []
    ratio2_values = []
    jet1_values = []
    jet2_values = []
    ks = []
    k_over_r = []
    coincidence_count = 0
    coincidence_tests = 0

    per_curve = []
    PsiP_records = []

    for p, a, b, r, P0 in curves:
        pow_table = [1]
        for _ in range(PRECISION_K):
            pow_table.append(pow_table[-1] * p)
        K = PRECISION_K
        M3 = pow_table[3]

        # Canonical lift coefficient N == 0 mod p^2, N == 1 mod r.
        inv_p2 = pow(pow(p, 2, r), -1, r)
        N = (p * p * inv_p2) % (r * p * p)
        # N is in (0, r*p^2) and satisfies both congruences.
        assert N % (p * p) == 0 and N % r == 1

        P_min = minimal_hensel_lift(P0[0], P0[1], a, b, p, K)
        P_can = jac_mul(N, P_min, a, p, pow_table)
        # Check [r]P_can == O in E(Z/p^3Z).
        rP_can = jac_mul(r, P_can, a, p, pow_table)
        psi_rP_can, indP = formal_log_psi(rP_can, p)
        if indP:
            canonical_indeterminate += 1
        # P canonical check is shared; count it per target below when needed.
        rP_min = jac_mul(r, P_min, a, p, pow_table)
        psi_P, indPmin = formal_log_psi(rP_min, p)
        if indPmin:
            raise RuntimeError("P_min formal log indeterminate")
        PsiP_records.append((p, psi_P, indP, psi_rP_can))

        curve_stats = {
            "p": p, "a": a, "b": b, "r": r,
            "N_bits": N.bit_length(),
            "P_psi_rP_can": psi_rP_can,
            "P_psi_rP_min": psi_P,
        }
        per_curve.append(curve_stats)

        for _ in range(TARGETS_PER_CURVE):
            k = rng.randrange(1, r)
            Q0 = field_mul(k, P0, p, a)
            Q_min = minimal_hensel_lift(Q0[0], Q0[1], a, b, p, K)
            Q_can = jac_mul(N, Q_min, a, p, pow_table)

            # (1) canonical lift vanishing: [r]Q_can == O and [r]P_can == O.
            rQ_can = jac_mul(r, Q_can, a, p, pow_table)
            psi_rQ_can, indQ = formal_log_psi(rQ_can, p)
            if indQ:
                canonical_indeterminate += 1
            if psi_rQ_can == 0 and psi_rP_can == 0 and not indQ and not indP:
                canonical_zero_ok += 1

            # (2) exact fiber-offset equality psi([r]Q_min) == psi([r]T_Q).
            rQ_min = jac_mul(r, Q_min, a, p, pow_table)
            psi_Q, indQmin = formal_log_psi(rQ_min, p)
            if indQmin:
                raise RuntimeError("Q_min formal log indeterminate")
            T_Q = jac_add(Q_min, jac_neg(Q_can, p, pow_table), a, p, pow_table)
            # T_Q lies in E_1(Z/p^3Z).  In the parameter t = -x/y = -X*Z/Y,
            # the formal group law of y^2 = x^3 + ax + b satisfies
            # F(t1,t2) = t1 + t2 (mod p^4) for t1,t2 in p Z_p, because the
            # quadratic term vanishes by inversion parity and the first
            # non-additive term has total degree five.  Hence for T_Q in E_1,
            # t([r]T_Q) = r * t(T_Q) (mod p^3), which avoids the precision loss
            # of repeated projective additions of points near the identity.
            M = pow_table[3]
            tTQ, indTQ0 = formal_t(T_Q, p)
            if indTQ0:
                raise RuntimeError("T_Q formal parameter indeterminate")
            t_rTQ = (r * tTQ) % M
            if t_rTQ % p != 0:
                raise RuntimeError("T_Q is not in E_1")
            psi_TQ = (t_rTQ // p) % (p * p)
            if psi_Q == psi_TQ:
                fiber_equal_ok += 1

            # (3) ratios and Fermat-quotient jet coordinates.
            psiQ1 = psi_Q % p
            psiP1 = psi_P % p
            if psiP1 != 0:
                ratio1 = (psiQ1 * pow(psiP1, -1, p)) % p
                ratio1_values.append(ratio1)
                ratio1_defined += 1
            else:
                ratio1 = 0
            if psi_P % p != 0:
                ratio2 = (psi_Q * pow(psi_P, -1, p * p)) % (p * p)
                ratio2_values.append(ratio2)
                ratio2_defined += 1
            else:
                ratio2 = 0

            xQ = Q0[0]
            jet1 = delta_p_mod(xQ, p, 1)
            jet2 = delta_p_squared_mod_p(xQ, p)
            jet1_values.append(jet1)
            jet2_values.append(jet2)

            ks.append(k)
            k_over_r.append(k / r)

            # Coincidence with {+k, -k} mod p.
            kp = k % p
            negkp = (-k) % p
            for val in (ratio1 % p, ratio2 % p, jet1 % p, jet2 % p):
                coincidence_tests += 1
                if val == kp or val == negkp:
                    coincidence_count += 1

            total_instances += 1

    # Pooled Pearson correlations against k/r for all four leakage observables.
    corr_ratio1 = pearson(ratio1_values, k_over_r)
    corr_ratio2 = pearson(ratio2_values, k_over_r)
    corr_jet1 = pearson(jet1_values, k_over_r)
    corr_jet2 = pearson(jet2_values, k_over_r)
    max_abs_corr = max(abs(corr_ratio1), abs(corr_ratio2),
                       abs(corr_jet1), abs(corr_jet2))
    coincidence_rate = coincidence_count / coincidence_tests if coincidence_tests else 0.0

    # Also compute a pooled correlation over all normalized feature values.
    pooled_x = []
    pooled_y = []
    for vals in (ratio1_values, ratio2_values, jet1_values, jet2_values):
        if len(vals) == total_instances and vals:
            # Normalize each feature to [0,1] and pair with k/r.
            lo = min(vals)
            hi = max(vals)
            span = (hi - lo) if hi != lo else 1
            pooled_x.extend((v - lo) / span for v in vals)
            pooled_y.extend(k_over_r)
    corr_pooled_all = pearson(pooled_x, pooled_y)

    result = {
        "ok": (
            canonical_zero_ok == total_instances
            and canonical_indeterminate == 0
            and fiber_equal_ok == total_instances
            and ratio1_defined == total_instances
            and ratio2_defined == total_instances
            and coincidence_rate <= 0.01
            and max_abs_corr < 0.06
            and abs(corr_pooled_all) < 0.06
        ),
        "curves": len(curves),
        "instances": total_instances,
        "canonical_zero_ok": canonical_zero_ok,
        "canonical_indeterminate": canonical_indeterminate,
        "fiber_equal_ok": fiber_equal_ok,
        "ratio1_defined": ratio1_defined,
        "ratio2_defined": ratio2_defined,
        "coincidence_count": coincidence_count,
        "coincidence_tests": coincidence_tests,
        "coincidence_rate": round(coincidence_rate, 8),
        "corr_ratio1": round(corr_ratio1, 8),
        "corr_ratio2": round(corr_ratio2, 8),
        "corr_jet1": round(corr_jet1, 8),
        "corr_jet2": round(corr_jet2, 8),
        "max_abs_corr": round(max_abs_corr, 8),
        "corr_pooled_all": round(corr_pooled_all, 8),
        "seed": SEED,
        "curve_params": [{"p": p, "a": a, "b": b, "r": r} for p, a, b, r, _ in curves],
    }
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
