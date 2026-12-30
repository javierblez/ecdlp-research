#!/usr/bin/env python3
"""T-10428: Higher-dimension modular orthogonal LLL pseudorandomness.

For each p in {10007, 20011, 40009, 80021}, d in {8, 10, 12}, and
m in {1, ..., 100}, this script:

  * selects the deterministic curve E/F_p: y^2 = x^3 + x + b with the
    smallest b >= 1 that is nonsingular and has prime order r;
  * selects the generator G of minimal x-coordinate (with the canonical
    representative 0 <= y <= (p-1)/2) and certifies [r]G = O;
  * forms v_m = (x([m]G), ..., x([m+d-1]G)) in F_p^d;
  * builds an exact integer basis of Lambda_p^perp(v_m) = {u in Z^d :
    u.v_m = 0 mod p}, whose determinant is p;
  * reduces the basis with LLL at delta = 3/4 (exact rational arithmetic),
    first with SymPy's exact integer-domain LLL and then by an independent
    exact Lovasz/size-reduction certification in pure Python; a pure-Python
    exact LLL is used as a fallback if the fast path fails certification;
  * verifies det = p, orthogonality, the exact LLL bound, and the exact
    Lovasz/size-reduction conditions for every lattice;
  * compares the 100 curve values per (p,d) cell with 100 seeded uniform
    nonzero control vectors (seed 10400 + 100003*p + 101*d) using Welch
    two-sample z-scores, a Stouffer pooled Z over the 12 cells, and the
    Pearson correlation between m and rho_m.

The script prints one compact JSON object on stdout.  Progress goes to
stderr.  Total runtime is about 35 seconds on the reference machine and
memory use is small.
"""

import json
import math
import random
import sys
from fractions import Fraction

try:
    from sympy import Matrix, QQ
    HAVE_SYMPY = True
except Exception:
    HAVE_SYMPY = False

PRIMES = [10007, 20011, 40009, 80021]
DIMS = [8, 10, 12]
SHIFTS = 100
SEED = 10400
DELTA = Fraction(3, 4)
N_CELLS = len(PRIMES) * len(DIMS)
N_LATICES = N_CELLS * SHIFTS * 2  # 1200 curve + 1200 control = 2400


# ---------------------------------------------------------------------------
# Basic number theory and elliptic-curve helpers
# ---------------------------------------------------------------------------
def is_prime(n):
    """Deterministic trial-division primality test (n is at most ~1e5 here)."""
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


def tonelli_shanks(n, p):
    """Square root of n mod odd prime p, or None if n is a non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x = (x * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return x


def curve_order(p, a, b):
    """Exact #E(F_p) by the character sum p + 1 + sum_x chi(x^3+a x+b)."""
    s = 0
    for x in range(p):
        val = (x * x * x + a * x + b) % p
        if val == 0:
            continue
        leg = pow(val, (p - 1) // 2, p)
        s += 1 if leg == 1 else -1
    return p + 1 + s


def ec_add(P, Q, a, p):
    """Affine addition on y^2 = x^3 + a x + b over F_p; None is O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    """Double-and-add scalar multiplication."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def find_curve(p):
    """Smallest b >= 1 with 4+27b^2 != 0 mod p and prime #E(F_p)."""
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = curve_order(p, 1, b)
            if is_prime(r):
                return b, r
        b += 1


def minimal_b_certificate(p, b, r):
    """Confirm that no smaller positive b gives a nonsingular prime-order curve."""
    for bp in range(1, b):
        if (4 + 27 * bp * bp) % p == 0:
            continue
        if is_prime(curve_order(p, 1, bp)):
            return False
    return True


def find_generator(p, a, b, r):
    """Generator with minimal x and 0 <= y <= (p-1)/2, [r]G = O."""
    for x in range(p):
        val = (x * x * x + a * x + b) % p
        if val == 0:
            # The unique point (x,0) has order 2, hence is not a generator
            # for the odd prime r.
            continue
        if pow(val, (p - 1) // 2, p) != 1:
            continue
        y = tonelli_shanks(val, p)
        if y is None:
            continue
        if y > (p - 1) // 2:
            y = p - y
        G = (x, y)
        if ec_mul(r, G, a, p) is None:
            return G
    raise RuntimeError("no generator found")


def minimal_x_certificate(p, a, b, r, xG):
    """Confirm no smaller x-coordinate gives a point of order r."""
    for x in range(xG):
        val = (x * x * x + a * x + b) % p
        if val == 0:
            continue
        if pow(val, (p - 1) // 2, p) != 1:
            continue
        y = tonelli_shanks(val, p)
        if y is None:
            continue
        if y > (p - 1) // 2:
            y = p - y
        if ec_mul(r, (x, y), a, p) is None:
            return False
    return True


# ---------------------------------------------------------------------------
# Exact lattice basis and exact certification
# ---------------------------------------------------------------------------
def build_basis(v, p):
    """Exact integer basis of Lambda_p^perp(v) = {u in Z^d : u.v = 0 mod p}.

    Choose a pivot k with v_k != 0 mod p.  The rows are p e_k and, for each
    i != k, e_i + c_i e_k with c_i = -v_i v_k^{-1} mod p.  This lattice is
    contained in the orthogonal complement and has determinant p, so it is
    exactly the full orthogonal complement.
    """
    d = len(v)
    k = next(i for i in range(d) if v[i] % p != 0)
    inv = pow(v[k] % p, p - 2, p)
    rows = [[p if t == k else 0 for t in range(d)]]
    for i in range(d):
        if i == k:
            continue
        row = [0] * d
        row[i] = 1
        row[k] = (-v[i] * inv) % p
        rows.append(row)
    return rows


def recompute_gs(B, n):
    """Exact rational Gram-Schmidt: Bstar, mu, squared norms."""
    Bstar = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    mu = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    norm2 = [Fraction(0) for _ in range(n)]
    for i in range(n):
        v = [Fraction(B[i][j]) for j in range(n)]
        for j in range(i):
            s = sum(v[k] * Bstar[j][k] for k in range(n))
            mu[i][j] = s / norm2[j]
            for k in range(n):
                v[k] -= mu[i][j] * Bstar[j][k]
        Bstar[i] = v
        norm2[i] = sum(x * x for x in v)
    return Bstar, mu, norm2


def det_bareiss(M):
    """Exact integer determinant via fraction-free Bareiss elimination."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
        for i in range(k + 1, n):
            A[i][k] = 0
    return sign * A[n - 1][n - 1]


def lll_exact(B, delta=DELTA):
    """Pure-Python exact LLL (exact Fraction Gram-Schmidt), delta = 3/4.

    This is the fallback/certification path.  It is correct but slower than
    the SymPy fast path, so it is not used for the full 2400-lattice run.
    """
    n = len(B)
    B = [list(map(int, row)) for row in B]
    Bstar, mu, norm2 = recompute_gs(B, n)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = mu[k][j] + Fraction(1, 2)
            qr = q.numerator // q.denominator
            if qr != 0:
                for t in range(n):
                    B[k][t] -= qr * B[j][t]
                for l in range(j):
                    mu[k][l] -= qr * mu[j][l]
                mu[k][j] -= qr
        if norm2[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm2[k - 1]:
            k += 1
        else:
            B[k - 1], B[k] = B[k], B[k - 1]
            Bstar, mu, norm2 = recompute_gs(B, n)
            k = max(k - 1, 1)
    return B


def lll_sympy(B):
    """Exact LLL on the integer basis with delta = 3/4 (SymPy QQ arithmetic)."""
    M = Matrix(B)
    R = M.lll(delta=QQ(3, 4))
    return [[int(x) for x in row] for row in R.tolist()]


def certify_lattice(B, v, p, d):
    """Exact certification of one reduced lattice.

    Checks |det| = p, orthogonality of every row to v mod p, the exact LLL
    bound, and all exact size-reduction and Lovasz conditions at delta = 3/4.
    Returns (ok, norm2_b1, reason).
    """
    if abs(det_bareiss(B)) != p:
        return False, None, "det"
    for row in B:
        if sum(row[t] * v[t] for t in range(d)) % p != 0:
            return False, None, "orthogonality"
    n1 = sum(x * x for x in B[0])
    # (||b1||^2)^d <= 2^(d(d-1)/2) p^2  <=>  ||b1|| <= 2^((d-1)/4) p^(1/d)
    if n1 ** d > (1 << (d * (d - 1) // 2)) * p * p:
        return False, None, "lll_bound"
    Bstar, mu, norm2 = recompute_gs(B, d)
    for k in range(1, d):
        for j in range(k):
            if abs(mu[k][j]) > Fraction(1, 2):
                return False, None, "size_reduction"
        if norm2[k] < (Fraction(3, 4) - mu[k][k - 1] ** 2) * norm2[k - 1]:
            return False, None, "lovasz"
    return True, n1, None


def reduce_basis(B, v, p, d):
    """Return a certified delta = 3/4 LLL basis, with exact fallback."""
    if HAVE_SYMPY:
        C = lll_sympy(B)
        ok, n1, reason = certify_lattice(C, v, p, d)
        if ok:
            return C, n1, None
    C = lll_exact(B, DELTA)
    ok, n1, reason = certify_lattice(C, v, p, d)
    if ok:
        return C, n1, None
    raise RuntimeError("LLL certification failed: " + str(reason))


# ---------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------
def mean(xs):
    return sum(xs) / len(xs)


def sample_sd(xs):
    m = mean(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / (len(xs) - 1))


def pearson(xs, ys):
    mx = mean(xs)
    my = mean(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0 or dy == 0:
        return 0.0
    return num / (dx * dy)


def welch_z(curve, ctrl):
    mc = mean(curve)
    mk = mean(ctrl)
    vc = sample_sd(curve) ** 2 / len(curve)
    vk = sample_sd(ctrl) ** 2 / len(ctrl)
    return (mc - mk) / math.sqrt(vc + vk)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------
def main():
    t0 = __import__("time").time()
    curves = []
    cells = []
    total = 0
    violations = []
    max_abs_z = 0.0
    max_abs_r = 0.0
    stouffer_sum = 0.0

    for p in PRIMES:
        b, r = find_curve(p)
        if not minimal_b_certificate(p, b, r):
            raise RuntimeError("minimal-b certification failed for p=%d" % p)
        G = find_generator(p, 1, b, r)
        if not minimal_x_certificate(p, 1, b, r, G[0]):
            raise RuntimeError("minimal-x certification failed for p=%d" % p)
        if ec_mul(r, G, 1, p) is not None:
            raise RuntimeError("[r]G != O for p=%d" % p)
        # [r-1]G = -G, and negation keeps x fixed while negating y.
        neg = (G[0] % p, (-G[1]) % p)
        if ec_mul(r - 1, G, 1, p) != neg:
            raise RuntimeError("[r-1]G != -G for p=%d" % p)
        curves.append({
            "p": p,
            "a": 1,
            "b": b,
            "r": r,
            "r_prime": True,
            "b_minimal": True,
            "G": [G[0], G[1]],
            "x_minimal_generator": True,
            "rG_is_infinity": True,
            "r_minus_1G_equals_negG": True,
        })
        print("curve p=%d b=%d r=%d G=%s" % (p, b, r, G), file=sys.stderr)

        # x-coordinates of [k]G for k = 1, ..., 111 (enough for m+d-1 <= 111).
        xs = [None]
        P = G
        for k in range(1, 112):
            xs.append(P[0])
            P = ec_add(P, G, 1, p)

        for d in DIMS:
            curve_rhos = []
            ctrl_rhos = []
            for m in range(1, SHIFTS + 1):
                v = [x % p for x in xs[m:m + d]]
                B, n1, reason = reduce_basis(build_basis(v, p), v, p, d)
                total += 1
                if reason is not None:
                    violations.append({"kind": "curve", "p": p, "d": d,
                                       "m": m, "reason": reason})
                curve_rhos.append(math.sqrt(n1) / (p ** (1.0 / d)))

            rng = random.Random(SEED + 100003 * p + 101 * d)
            for _ in range(SHIFTS):
                # Uniform on F_p^d \ {0} by rejection sampling.
                while True:
                    w = [rng.randrange(p) for _ in range(d)]
                    if any(w):
                        break
                B, n1, reason = reduce_basis(build_basis(w, p), w, p, d)
                total += 1
                if reason is not None:
                    violations.append({"kind": "control", "p": p, "d": d,
                                       "reason": reason})
                ctrl_rhos.append(math.sqrt(n1) / (p ** (1.0 / d)))

            z = welch_z(curve_rhos, ctrl_rhos)
            rr = pearson(list(range(1, SHIFTS + 1)), curve_rhos)
            max_abs_z = max(max_abs_z, abs(z))
            max_abs_r = max(max_abs_r, abs(rr))
            stouffer_sum += z
            cells.append({
                "p": p,
                "d": d,
                "curve_mean_rho": mean(curve_rhos),
                "curve_sd_rho": sample_sd(curve_rhos),
                "control_mean_rho": mean(ctrl_rhos),
                "control_sd_rho": sample_sd(ctrl_rhos),
                "welch_z": z,
                "pearson_r_m_rho": rr,
                "violations": 0,
            })
            print("cell p=%d d=%d z=%.6f r=%.6f" % (p, d, z, rr),
                  file=sys.stderr)

    stouffer_z = stouffer_sum / math.sqrt(N_CELLS)
    thresholds = {
        "max_abs_welch_z": 3.5,
        "abs_stouffer_z": 2.5,
        "max_abs_pearson_r": 0.35,
    }
    criteria_met = (
        not violations
        and max_abs_z <= thresholds["max_abs_welch_z"]
        and abs(stouffer_z) <= thresholds["abs_stouffer_z"]
        and max_abs_r <= thresholds["max_abs_pearson_r"]
        and total == N_LATICES
    )
    result = {
        "ok": bool(criteria_met),
        "task": "T-10428",
        "n_curves": len(PRIMES),
        "n_cells": N_CELLS,
        "n_curve_lattices": N_CELLS * SHIFTS,
        "n_control_lattices": N_CELLS * SHIFTS,
        "n_lattices": total,
        "violations": len(violations),
        "violation_details": violations[:10],
        "max_abs_welch_z": max_abs_z,
        "stouffer_z": stouffer_z,
        "max_abs_pearson_r": max_abs_r,
        "thresholds": thresholds,
        "all_criteria_met": bool(criteria_met),
        "runtime_s": round(__import__("time").time() - t0, 3),
        "curves": curves,
        "cells": cells,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
