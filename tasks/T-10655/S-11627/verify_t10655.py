#!/usr/bin/env python3
"""
T-10655: Low-x factor-base 2-decomposition relation density and Semaev S_3
pseudorandomness on prime-order E(F_p).

Pure Python 3 standard-library implementation.

For each p in {1009, 1511, 2003, 2503, 3001, 4001} we take the minimal b >= 1
such that E_p: y^2 = x^3 + x + b over F_p has nonsingular discriminant and odd
prime order r_p != p.  The low-x factor base is

    F_p = {(x,y) in E_p(F_p) minus {O} : 0 <= x < floor(2 sqrt(p))}.

For every Q in E_p(F_p) minus {O} we count ordered decompositions
N_2(Q) = #{(P1,P2) in F_p x F_p : P1 + P2 = Q}.  The relation rate is

    rho = #{Q != O : N_2(Q) > 0} / (r_p - 1),

and the collision second moment is

    C_2 = (r_p - 1)^{-1} sum_{Q != O} N_2(Q)^2.

We compare the low-x base with K = 40 matched random negation-closed bases of
the same size.  The primary control streams use independent Mersenne Twister
seeds SEED_BASE + p + 1000*k (k = 0, ..., 39); a sensitivity analysis uses one
sequential stream seeded SEED_BASE + p.  Both must satisfy the task thresholds.

The script verifies exactly:
  * M_p is even;
  * N_2(O) = M_p and sum_{Q != O} N_2(Q) = M_p(M_p - 1);
  * N_2(-Q) = N_2(Q) for every Q;
  * N_2(Q) mod 2 = 1_{[2^{-1} mod r_p] Q in F_p};
  * S_3(x(P1), x(P2), x(P1+P2)) == 0 mod p for every ordered factor-base pair
    with distinct x-coordinates.

The final stdout line is a compact JSON object with the key "ok".
"""

import json
import math
import random
import sys

PRIMES = (1009, 1511, 2003, 2503, 3001, 4001)
K_CONTROLS = 40
SEED_BASE = 20260000


def is_prime(n):
    """Deterministic trial-division primality test (n is at most a few thousand)."""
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


def sqrt_mod(v, p):
    """Return a square root of v modulo p, or None if v is a non-residue."""
    v %= p
    if v == 0:
        return 0
    if pow(v, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(v, (p + 1) // 4, p)
        return y if (y * y) % p == v else None
    # Tonelli-Shanks for p % 4 == 1.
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
    t = pow(v, q, p)
    r = pow(v, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def curve_order(p, b):
    """Exact #E(F_p) by summing the number of points above each x."""
    count = 1  # point at infinity
    for x in range(p):
        v = (x * x * x + x + b) % p
        if v == 0:
            count += 1
        elif pow(v, (p - 1) // 2, p) == 1:
            count += 2
    return count


def find_minimal_b(p):
    """Minimal b >= 1 with nonsingular E_p and odd prime order r != p."""
    b = 1
    while True:
        if (-16 * (4 + 27 * b * b)) % p != 0:
            r = curve_order(p, b)
            if r != p and r % 2 == 1 and is_prime(r):
                return b, r
        b += 1
        if b > p:
            raise RuntimeError(f"no suitable b found for p={p}")


def build_all_points(p, b):
    """Map x -> list of y-coordinates (one or two entries) for E_p."""
    by_x = {}
    for x in range(p):
        v = (x * x * x + x + b) % p
        if v == 0:
            by_x[x] = [0]
        else:
            y = sqrt_mod(v, p)
            if y is not None:
                by_x[x] = [y, (-y) % p]
    return by_x


def build_factor_base(by_x, B):
    """All non-infinity points with 0 <= x < B."""
    pts = []
    for x in sorted(by_x):
        if x >= B:
            break
        pts.extend((x, y) for y in by_x[x])
    return pts


def build_control(by_x, M, seed):
    """Matched random negation-closed base of size M.

    Choose M/2 distinct x-coordinates uniformly without replacement and take
    both points above each chosen x (both y signs).
    """
    rng = random.Random(seed)
    available_x = sorted(by_x)
    chosen = rng.sample(available_x, M // 2)
    pts = []
    for x in chosen:
        pts.extend((x, y) for y in by_x[x])
    if len(pts) != M:
        raise AssertionError(f"control size {len(pts)} != M={M}")
    return pts


def add(P, Q, p):
    """Affine addition on y^2 = x^3 + x + b over F_p (b is implicit)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None  # P + (-P) = O
        # Doubling: lambda = (3x^2 + 1) / (2y).
        lam = (3 * x1 * x1 + 1) * pow((2 * y1) % p, p - 2, p) % p
    else:
        # Addition: lambda = (y2 - y1) / (x2 - x1).
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(k, P, p):
    """k*P by double-and-add."""
    R = None
    A = P
    while k:
        if k & 1:
            R = add(R, A, p)
        A = add(A, A, p)
        k >>= 1
    return R


def compute_N2(F, p):
    """Ordered-pair counts N_2(Q) for Q in E(F_p), with None denoting O."""
    counts = {}
    for P1 in F:
        for P2 in F:
            Q = add(P1, P2, p)
            counts[Q] = counts.get(Q, 0) + 1
    return counts


def compute_rho_C2(counts, M, r):
    """Relation rate and collision second moment from N_2."""
    nonzero = sum(1 for Q, c in counts.items() if Q is not None and c > 0)
    rho = nonzero / (r - 1)
    C2 = sum(c * c for Q, c in counts.items() if Q is not None) / (r - 1)
    return rho, C2


def S3(x1, x2, x3, p, b):
    """Third Semaev summation polynomial for y^2 = x^3 + x + b."""
    return (
        (x1 - x2) ** 2 * x3 ** 2
        - 2 * ((x1 + x2) * (x1 * x2 + 1) + 2 * b) * x3
        + (x1 * x2 - 1) ** 2
        - 4 * b * (x1 + x2)
    ) % p


def verify_invariants(p, b, r, F, counts, M):
    """Return a list of invariant violations and the number of S_3 pairs checked."""
    violations = []

    if M % 2 != 0:
        violations.append(f"M_p={M} is odd")

    if counts.get(None) != M:
        violations.append(f"N_2(O)={counts.get(None)} != M_p={M}")

    mass = sum(c for Q, c in counts.items() if Q is not None)
    if mass != M * (M - 1):
        violations.append(f"mass conservation: sum N_2={mass} != M(M-1)={M*(M-1)}")

    def neg(P):
        return None if P is None else (P[0], (-P[1]) % p)

    for Q, c in counts.items():
        if counts.get(neg(Q)) != c:
            violations.append(f"negation symmetry failed at Q={Q}")
            break

    inv2 = (r + 1) // 2  # 2^{-1} mod r because r is odd
    Fset = set(F)
    for Q, c in counts.items():
        half = scalar_mul(inv2, Q, p) if Q is not None else None
        expected = 1 if half in Fset else 0
        if c % 2 != expected:
            violations.append(
                f"parity failed at Q={Q}: N_2={c} mod 2, expected {expected}"
            )
            break

    s3_checked = 0
    s3_violations = 0
    for P1 in F:
        x1, _ = P1
        for P2 in F:
            x2, _ = P2
            if x1 == x2:
                continue
            s3_checked += 1
            Q = add(P1, P2, p)
            if Q is None:
                # With x1 != x2 this should not occur, but check it anyway.
                s3_violations += 1
                continue
            x3 = Q[0]
            if S3(x1, x2, x3, p, b) != 0:
                s3_violations += 1
                if s3_violations <= 5:
                    violations.append(
                        f"S_3 failed for P1={P1}, P2={P2}, x3={x3}: "
                        f"S_3={S3(x1, x2, x3, p, b)}"
                    )
    if s3_violations:
        violations.append(f"S_3: {s3_violations} violations among {s3_checked} pairs")

    return violations, s3_checked


def zscore(obs, controls):
    """Standardized score with sample standard deviation (ddof=1)."""
    n = len(controls)
    if n < 2:
        return 0.0
    mean = sum(controls) / n
    var = sum((x - mean) ** 2 for x in controls) / (n - 1)
    if var == 0:
        return 0.0
    return (obs - mean) / math.sqrt(var)


def stouffer(zs):
    """Stouffer pooled Z = sum(z) / sqrt(k)."""
    return sum(zs) / math.sqrt(len(zs))


def main():
    curves = []
    all_violations = []

    for p in PRIMES:
        b, r = find_minimal_b(p)
        B = math.floor(2 * math.sqrt(p))
        by_x = build_all_points(p, b)
        F = build_factor_base(by_x, B)
        M = len(F)

        if M % 2 != 0:
            raise AssertionError(f"M_p is odd for p={p}")

        counts = compute_N2(F, p)
        violations, s3_checked = verify_invariants(p, b, r, F, counts, M)
        all_violations.extend((p, v) for v in violations)
        rho, C2 = compute_rho_C2(counts, M, r)

        # Primary controls: independent MT streams SEED_BASE + p + 1000*k.
        ctrl_rho = []
        ctrl_C2 = []
        for k in range(K_CONTROLS):
            seed = SEED_BASE + p + 1000 * k
            G = build_control(by_x, M, seed)
            gcounts = compute_N2(G, p)
            rg, cg = compute_rho_C2(gcounts, M, r)
            ctrl_rho.append(rg)
            ctrl_C2.append(cg)

        z_rho = zscore(rho, ctrl_rho)
        z_C2 = zscore(C2, ctrl_C2)

        # Sensitivity: a single sequential MT stream seeded SEED_BASE + p.
        rng = random.Random(SEED_BASE + p)
        ctrl_rho_seq = []
        ctrl_C2_seq = []
        available_x = sorted(by_x)
        for _ in range(K_CONTROLS):
            chosen = rng.sample(available_x, M // 2)
            G = []
            for x in chosen:
                G.extend((x, y) for y in by_x[x])
            gcounts = compute_N2(G, p)
            rg, cg = compute_rho_C2(gcounts, M, r)
            ctrl_rho_seq.append(rg)
            ctrl_C2_seq.append(cg)

        z_rho_seq = zscore(rho, ctrl_rho_seq)
        z_C2_seq = zscore(C2, ctrl_C2_seq)

        curves.append(
            {
                "p": p,
                "b": b,
                "r": r,
                "B_p": B,
                "M_p": M,
                "rho": rho,
                "C2": C2,
                "z_rho": z_rho,
                "z_C2": z_C2,
                "control_rho_mean": sum(ctrl_rho) / len(ctrl_rho),
                "control_rho_sd": math.sqrt(
                    sum((x - sum(ctrl_rho) / len(ctrl_rho)) ** 2 for x in ctrl_rho)
                    / (len(ctrl_rho) - 1)
                ),
                "control_C2_mean": sum(ctrl_C2) / len(ctrl_C2),
                "control_C2_sd": math.sqrt(
                    sum((x - sum(ctrl_C2) / len(ctrl_C2)) ** 2 for x in ctrl_C2)
                    / (len(ctrl_C2) - 1)
                ),
                "s3_pairs_checked": s3_checked,
                "invariant_violations": len(violations),
                "z_rho_single_stream": z_rho_seq,
                "z_C2_single_stream": z_C2_seq,
            }
        )

    Z_rho = stouffer([c["z_rho"] for c in curves])
    Z_C2 = stouffer([c["z_C2"] for c in curves])
    Z_rho_seq = stouffer([c["z_rho_single_stream"] for c in curves])
    Z_C2_seq = stouffer([c["z_C2_single_stream"] for c in curves])

    max_abs_z_rho = max(abs(c["z_rho"]) for c in curves)
    max_abs_z_C2 = max(abs(c["z_C2"]) for c in curves)
    max_abs_z_rho_seq = max(abs(c["z_rho_single_stream"]) for c in curves)
    max_abs_z_C2_seq = max(abs(c["z_C2_single_stream"]) for c in curves)

    primary_ok = (
        not all_violations
        and max_abs_z_rho <= 3.0
        and max_abs_z_C2 <= 3.0
        and abs(Z_rho) <= 2.5
        and abs(Z_C2) <= 2.5
    )
    sensitivity_ok = (
        max_abs_z_rho_seq <= 3.0
        and max_abs_z_C2_seq <= 3.0
        and abs(Z_rho_seq) <= 2.5
        and abs(Z_C2_seq) <= 2.5
    )
    ok = primary_ok and sensitivity_ok

    result = {
        "ok": ok,
        "task": "T-10655",
        "verdict": "SUPPORTED" if ok else "REFUTED",
        "n_curves": len(curves),
        "invariant_violations": len(all_violations),
        "max_abs_z_rho": max_abs_z_rho,
        "max_abs_z_C2": max_abs_z_C2,
        "pooled_Z_rho": Z_rho,
        "pooled_Z_C2": Z_C2,
        "max_abs_z_rho_single_stream": max_abs_z_rho_seq,
        "max_abs_z_C2_single_stream": max_abs_z_C2_seq,
        "pooled_Z_rho_single_stream": Z_rho_seq,
        "pooled_Z_C2_single_stream": Z_C2_seq,
        "primary_control_seeding": "SEED_BASE + p + 1000*k for k=0..39",
        "sensitivity_control_seeding": "one sequential MT stream SEED_BASE + p",
        "criteria": {
            "zero_invariant_violations": len(all_violations) == 0,
            "per_curve_abs_z_le_3": max_abs_z_rho <= 3.0 and max_abs_z_C2 <= 3.0,
            "pooled_abs_Z_le_2.5": abs(Z_rho) <= 2.5 and abs(Z_C2) <= 2.5,
            "sensitivity_per_curve_abs_z_le_3": (
                max_abs_z_rho_seq <= 3.0 and max_abs_z_C2_seq <= 3.0
            ),
            "sensitivity_pooled_abs_Z_le_2.5": (
                abs(Z_rho_seq) <= 2.5 and abs(Z_C2_seq) <= 2.5
            ),
        },
        "per_curve": curves,
    }

    print("T-10655 exact census")
    print("-------------------")
    print(f"{'p':>5} {'b':>4} {'r':>5} {'B':>4} {'M':>4} "
          f"{'rho':>10} {'C2':>10} {'z_rho':>8} {'z_C2':>8} {'viol':>5}")
    for c in curves:
        print(
            f"{c['p']:5d} {c['b']:4d} {c['r']:5d} {c['B_p']:4d} {c['M_p']:4d} "
            f"{c['rho']:10.6f} {c['C2']:10.6f} "
            f"{c['z_rho']:8.4f} {c['z_C2']:8.4f} {c['invariant_violations']:5d}"
        )
    print()
    print(f"Primary controls: independent MT streams SEED_BASE+p+1000*k")
    print(f"  max |z_rho| = {max_abs_z_rho:.6f}, max |z_C2| = {max_abs_z_C2:.6f}")
    print(f"  pooled Z_rho = {Z_rho:.6f}, pooled Z_C2 = {Z_C2:.6f}")
    print(f"Sensitivity: one sequential MT stream SEED_BASE+p")
    print(f"  max |z_rho| = {max_abs_z_rho_seq:.6f}, max |z_C2| = {max_abs_z_C2_seq:.6f}")
    print(f"  pooled Z_rho = {Z_rho_seq:.6f}, pooled Z_C2 = {Z_C2_seq:.6f}")
    print(f"Invariant violations: {len(all_violations)}")
    print(f"Verdict: {'SUPPORTED' if ok else 'REFUTED'}")
    print()
    print("DETAILED_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    # The final line must be a valid JSON object.
    print(json.dumps({"ok": ok}, separators=(",", ":")))


if __name__ == "__main__":
    main()
