#!/usr/bin/env python3
"""
T-10656: Three-term arithmetic progression and sumset pseudorandomness
of low-x subsets on prime-order E(F_p).

Pure Python 3 (stdlib only). Self-contained verifier.

For each prime p in {509, 607, 709, 811, 911, 1013}:
  - Find minimal b_p >= 1 with 4 + 27 b_p^2 != 0 (mod p),
    r_p = #E_p(F_p) an odd prime, r_p != p.
  - Generator P_p: minimal x, then minimal y in {0, ..., p-1}.
  - Low-x subset A_p of size m_p = floor(2 sqrt(p)): scan x=0,1,...,
    include canonical point (x,y) with 0 <= y <= (p-1)/2 when rhs is QR.
  - Compute T3(A), Sigma(A), Fourier transform, Lambda(A).
  - Verify exact Fourier 3-AP identity and spectral bound.
  - Generate C=60 random controls via random.Random(1000003 + p).
  - Compute z-scores and pooled Stouffer statistics.

Hypothesis: all exact identities hold with zero violations; |z| <= 3.0
per curve; pooled |Z| <= 2.5.
"""

import math
import cmath
import random
import json
import sys
import time

PRIMES = [509, 607, 709, 811, 911, 1013]
C = 60                      # controls per curve
TOL = 1e-6                  # Fourier identity tolerance
Z_THRESH = 3.0              # per-curve z-score threshold
POOLED_Z_THRESH = 2.5       # pooled Stouffer threshold
A_COEFF = 1                 # curve: y^2 = x^3 + x + b


# ---------------------------------------------------------------------------
# Number theory
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def tonelli_shanks(n, p):
    """Return sqrt of n mod p in [0, (p-1)/2], or None if n is not a QR."""
    n = n % p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return min(y, p - y)
    # Full Tonelli-Shanks for p ≡ 1 (mod 4)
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
    r_val = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return min(r_val, p - r_val)
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r_val = (r_val * b) % p


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (short Weierstrass, a = 1)
# ---------------------------------------------------------------------------
def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def count_points(p, a, b):
    """#E(F_p) including point at infinity."""
    count = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            count += 2
    return count


def find_curve_and_generator(p):
    """Return (b, r, P) for minimal b giving prime order r != p."""
    b = 1
    while True:
        if (4 + 27 * b * b) % p == 0:
            b += 1
            continue
        r = count_points(p, A_COEFF, b)
        if r % 2 == 1 and is_prime(r) and r != p:
            # Generator: minimal x, then minimal y in {0,...,p-1}
            for x in range(p):
                rhs = (x * x * x + A_COEFF * x + b) % p
                y = tonelli_shanks(rhs, p)
                if y is None:
                    continue
                # y is already the canonical root in [0, (p-1)/2]
                P = (x, y)
                if ec_mul(r, P, p, A_COEFF) is None:
                    return b, r, P
                # If y != 0 and y != p-y (i.e., rhs != 0 and y != p/2),
                # the other point (x, p-y) has larger y, so skip.
                # If rhs == 0, y == 0 and p-y == 0, same point.
        b += 1


def build_dlog_table(P, r, p, a):
    """Map each point (including None=O -> dlog 0) to its dlog base P."""
    table = {}
    R = None
    for k in range(r):
        table[R] = k
        R = ec_add(R, P, p, a)
    return table


def build_low_x_subset(p, b, m, dlog_table):
    """Return sorted list of dlogs of A_p (size m), scanning x upward."""
    dlogs = []
    count = 0
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        P = (x, y)
        k = dlog_table.get(P)
        if k is None:
            continue
        dlogs.append(k)
        count += 1
        if count == m:
            break
    return dlogs


# ---------------------------------------------------------------------------
# Additive combinatorics on Z/rZ
# ---------------------------------------------------------------------------
def compute_T3(S, r):
    """T_3(A) = #{(u,v,w) in S^3 : u + w = 2v mod r}."""
    S_set = set(S)
    count = 0
    for u in S:
        for v in S:
            w = (2 * v - u) % r
            if w in S_set:
                count += 1
    return count


def compute_sumset(S, r):
    """|A + A| in Z/rZ."""
    sums = set()
    for u in S:
        for v in S:
            sums.add((u + v) % r)
    return len(sums)


def compute_fourier(S, r, omega_powers):
    """Fourier transform of 1_A on Z/rZ using precomputed roots of unity."""
    fourier = []
    for xi in range(r):
        val = 0j
        for s in S:
            val += omega_powers[(xi * s) % r]
        fourier.append(val)
    return fourier


def verify_fourier_3ap(T3, fourier, r):
    """Exact Fourier 3-AP identity: T3 = (1/r) sum_xi hat(xi)^2 hat(-2xi)."""
    total = 0j
    for xi in range(r):
        neg_2xi = (-2 * xi) % r
        total += fourier[xi] * fourier[xi] * fourier[neg_2xi]
    rhs = total / r
    return abs(T3 - rhs.real) < TOL


def verify_spectral_bound(T3, m, r, Lambda):
    """|T3 - m^3/r| <= Lambda * (m - m^2/r)."""
    lhs = abs(T3 - m ** 3 / r)
    rhs_bound = Lambda * (m - m ** 2 / r)
    return lhs <= rhs_bound + 1e-12


def mean_std(values, ddof=0):
    n = len(values)
    mu = sum(values) / n
    if n <= ddof:
        return mu, 0.0
    var = sum((x - mu) ** 2 for x in values) / (n - ddof)
    return mu, math.sqrt(var)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    results = {}
    all_ok = True

    for p in PRIMES:
        # --- Curve and generator ---
        b, r, P = find_curve_and_generator(p)
        m = int(math.floor(2 * math.sqrt(p)))

        # --- dlog table ---
        dlog_table = build_dlog_table(P, r, p, A_COEFF)

        # --- Roots of unity for this curve ---
        omega = cmath.exp(2j * math.pi / r)
        omega_powers = [1] * r
        for k in range(1, r):
            omega_powers[k] = omega_powers[k - 1] * omega

        # --- Target subset ---
        A_dlogs = build_low_x_subset(p, b, m, dlog_table)
        assert len(A_dlogs) == m, f"p={p}: expected {m} points, got {len(A_dlogs)}"

        T3_A = compute_T3(A_dlogs, r)
        Sigma_A = compute_sumset(A_dlogs, r)
        fourier_A = compute_fourier(A_dlogs, r, omega_powers)
        Lambda_A = max(abs(fourier_A[xi]) for xi in range(1, r))

        f3ap_ok = verify_fourier_3ap(T3_A, fourier_A, r)
        spec_ok = verify_spectral_bound(T3_A, m, r, Lambda_A)

        # --- Controls ---
        rng = random.Random(1000003 + p)
        ctrl_T3 = []
        ctrl_Sigma = []
        ctrl_violations = 0

        for _ in range(C):
            cd = rng.sample(range(1, r), m)  # dlogs in {1,...,r-1}
            t3 = compute_T3(cd, r)
            sig = compute_sumset(cd, r)
            ctrl_T3.append(t3)
            ctrl_Sigma.append(sig)

            fc = compute_fourier(cd, r, omega_powers)
            Lc = max(abs(fc[xi]) for xi in range(1, r))
            if not verify_fourier_3ap(t3, fc, r):
                ctrl_violations += 1
            if not verify_spectral_bound(t3, m, r, Lc):
                ctrl_violations += 1

        # --- Z-scores (population std, ddof=0) ---
        mu_t3, sd_t3 = mean_std(ctrl_T3, ddof=0)
        mu_sig, sd_sig = mean_std(ctrl_Sigma, ddof=0)

        z_t3 = (T3_A - mu_t3) / sd_t3 if sd_t3 > 0 else 0.0
        z_sig = (Sigma_A - mu_sig) / sd_sig if sd_sig > 0 else 0.0

        z_t3_ok = abs(z_t3) <= Z_THRESH
        z_sig_ok = abs(z_sig) <= Z_THRESH

        curve_ok = (f3ap_ok and spec_ok and ctrl_violations == 0
                    and z_t3_ok and z_sig_ok)
        if not curve_ok:
            all_ok = False

        results[p] = {
            "b": b,
            "r": r,
            "P_x": P[0],
            "P_y": P[1],
            "m": m,
            "T3_A": T3_A,
            "Sigma_A": Sigma_A,
            "Lambda_A": round(float(Lambda_A), 10),
            "mu_T3": round(mu_t3, 6),
            "sd_T3": round(sd_t3, 6),
            "mu_Sigma": round(mu_sig, 6),
            "sd_Sigma": round(sd_sig, 6),
            "z_T3": round(z_t3, 6),
            "z_Sigma": round(z_sig, 6),
            "z_T3_ok": z_t3_ok,
            "z_Sigma_ok": z_sig_ok,
            "fourier_3ap_ok": f3ap_ok,
            "spectral_ok": spec_ok,
            "control_violations": ctrl_violations,
            "curve_ok": curve_ok,
        }

    # --- Pooled Stouffer ---
    z_t3_list = [results[p]["z_T3"] for p in PRIMES]
    z_sig_list = [results[p]["z_Sigma"] for p in PRIMES]
    Z_pool_t3 = sum(z_t3_list) / math.sqrt(6)
    Z_pool_sig = sum(z_sig_list) / math.sqrt(6)
    Z_pool_t3_ok = abs(Z_pool_t3) <= POOLED_Z_THRESH
    Z_pool_sig_ok = abs(Z_pool_sig) <= POOLED_Z_THRESH

    if not Z_pool_t3_ok:
        all_ok = False
    if not Z_pool_sig_ok:
        all_ok = False

    verdict = "supports" if all_ok else "refutes"

    output = {
        "verdict": verdict,
        "all_ok": all_ok,
        "Z_pool_T3": round(Z_pool_t3, 6),
        "Z_pool_Sigma": round(Z_pool_sig, 6),
        "Z_pool_T3_ok": Z_pool_t3_ok,
        "Z_pool_Sigma_ok": Z_pool_sig_ok,
        "runtime_s": round(time.time() - t0, 2),
        "results": results,
    }

    print(json.dumps(output, indent=2))
    # Compact result JSON for the reproduce harness
    print(f"ECDLP_RESULT_JSON: {{\"ok\": true, \"verdict\": \"{verdict}\"}}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
