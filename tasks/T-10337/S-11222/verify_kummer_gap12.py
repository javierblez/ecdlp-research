#!/usr/bin/env python3
"""
T-10337: exact Kummer-line rational interpolation degrees on 12 new
small prime-order curves over p in {131,137,139,149,151,157}.

For a prime-order curve E/F_p : y^2 = x^3 + a*x + b with #E(F_p) = r prime,
put N = (r-1)/2.  Let P be an affine point (a generator because r is prime)
and let x_1,...,x_N be the distinct x-coordinates of P,2P,...,NP.

For a scalar n in {1,...,N}, sigma_n is defined on these N x-values by
sigma_n(x(kP)) = x(nkP).  A nonzero pair of polynomials (A,B) with
deg A, deg B <= d satisfies A(x_i) = sigma_n(x_i) B(x_i) for all i iff
the N x 2(d+1) homogeneous matrix

    M_d(n) = [x_i^0,...,x_i^d, -sigma_n(x_i) x_i^0,...,-sigma_n(x_i) x_i^d]

has a nonzero right null vector over F_p.  The exact minimal linear-system
degree is the smallest d with nullity(M_d(n)) > 0.  Nullity > 0 is monotone
in d (pad with zero coefficients), and by dimension counting it always holds
at d = floor(N/2) because 2(floor(N/2)+1) > N.

We collect the first two deterministic curves per prime by scanning
a=1..p-1, b=1..p-1, keeping nonsingular curves with r prime and
|p+1-r| < sqrt(2p).  For every non-small scalar n with n^2 > floor((N-1)/2)
we determine the exact minimal d by testing d=floor(N/2)-1 and binary
searching when deficient.

Pure Python standard library only.  Emits a final ECDLP_RESULT_JSON line.
"""

import json
import math


PRIMES = [131, 137, 139, 149, 151, 157]
TARGET_GAP = 12


# ---------------- finite field and elliptic curve primitives ----------------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return R


def curve_order_trace(p, a, b):
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    r = p + 1 + s
    return r, -s


def find_generator(p, a, b):
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if legendre(f, p) == 1:
            return (x, tonelli_shanks(f, p))
    return None


# ---------------- GF(p) column-echelon linear algebra ----------------

def basis_insert(basis, v, p, N):
    """Insert column v into a sorted column echelon basis over F_p.

    basis is a list of (pivot_index, vector) sorted by pivot_index.
    Each stored vector has zero entries below its pivot and a 1 at its pivot.
    Returns True iff v increases the rank.
    """
    for pivot, bv in basis:
        c = v[pivot]
        if c:
            for j in range(pivot, N):
                v[j] = (v[j] - c * bv[j]) % p
    piv = -1
    for j in range(N):
        if v[j]:
            piv = j
            break
    if piv < 0:
        return False
    inv = pow(v[piv], p - 2, p)
    for j in range(piv, N):
        v[j] = (v[j] * inv) % p
    pos = 0
    while pos < len(basis) and basis[pos][0] < piv:
        pos += 1
    basis.insert(pos, (piv, v))
    return True


def is_deficient(xs, ys, p, d):
    """Whether M_d = [V_d, -Y V_d] has a nonzero null vector."""
    N = len(xs)
    if 2 * (d + 1) > N:
        return True
    basis = []
    # V_d columns x^j, always independent for d+1 <= N.
    xp = [1] * N
    for _ in range(d + 1):
        if not basis_insert(basis, xp[:], p, N):
            raise AssertionError("Vandermonde column unexpectedly dependent")
        xp = [(xp[i] * xs[i]) % p for i in range(N)]
    # Y V_d columns -y_i x_i^j; a dependency gives a null vector.
    yp = ys[:]
    for _ in range(d + 1):
        col = [(-yp[i]) % p for i in range(N)]
        if not basis_insert(basis, col, p, N):
            return True
        yp = [(yp[i] * xs[i]) % p for i in range(N)]
    return False


def null_vector(xs, ys, p, d):
    """Return a nonzero null vector (A coefficients, B coefficients) at d."""
    N = len(xs)
    basis = []
    # Row representation: track a transformation vector alongside each basis
    # column to recover coefficients in the original 2(d+1) columns.
    cols = []
    xp = [1] * N
    for _ in range(d + 1):
        cols.append(xp[:])
        xp = [(xp[i] * xs[i]) % p for i in range(N)]
    yp = ys[:]
    for _ in range(d + 1):
        cols.append([(-yp[i]) % p for i in range(N)])
        yp = [(yp[i] * xs[i]) % p for i in range(N)]
    ncols = len(cols)
    # RREF on rows of the transposed system: find null vector of N x ncols.
    # Build list of columns first; do elimination on columns while maintaining
    # coefficient vectors in F_p^{ncols}.
    for ci, col in enumerate(cols):
        v = col[:]
        coeff = [0] * ncols
        coeff[ci] = 1
        for pivot, bv, bc in basis:
            c = v[pivot]
            if c:
                for j in range(pivot, N):
                    v[j] = (v[j] - c * bv[j]) % p
                for j in range(ncols):
                    coeff[j] = (coeff[j] - c * bc[j]) % p
        piv = -1
        for j in range(N):
            if v[j]:
                piv = j
                break
        if piv < 0:
            return coeff[:d + 1], coeff[d + 1:]
        inv = pow(v[piv], p - 2, p)
        for j in range(piv, N):
            v[j] = (v[j] * inv) % p
        for j in range(ncols):
            coeff[j] = (coeff[j] * inv) % p
        pos = 0
        while pos < len(basis) and basis[pos][0] < piv:
            pos += 1
        basis.insert(pos, (piv, v, coeff))
    return None


def eval_poly(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


# ---------------- deterministic curve collection ----------------

def collect_curves():
    curves = []
    for p in PRIMES:
        found = 0
        sqrt2p = math.sqrt(2 * p)
        for a in range(1, p):
            if found >= 2:
                break
            a3 = (a * a * a) % p
            for b in range(1, p):
                if found >= 2:
                    break
                if (4 * a3 + 27 * b * b) % p == 0:
                    continue
                r, t = curve_order_trace(p, a, b)
                if not is_prime(r) or abs(t) >= sqrt2p:
                    continue
                P = find_generator(p, a, b)
                N = (r - 1) // 2
                xvals = []
                cur = P
                for k in range(1, N + 1):
                    xvals.append(cur[0])
                    if k < N:
                        cur = ec_add(cur, P, a, p)
                assert len(set(xvals)) == N
                curves.append({
                    "p": p, "a": a, "b": b, "r": r, "t": t,
                    "N": N, "P": P, "xvals": xvals,
                })
                found += 1
    assert len(curves) == 12
    assert [c["p"] for c in curves] == sorted(PRIMES + PRIMES)
    return curves


def sigma_values(xvals, n, r, N):
    ys = []
    for k in range(1, N + 1):
        m = (n * k) % r
        if m > N:
            m = r - m
        ys.append(xvals[m - 1])
    return ys


def exact_min_degree(xs, ys, p):
    N = len(xs)
    half = N // 2
    # Strictly above half? At d=half nullity is forced by 2(half+1)>N.
    if half >= 1 and not is_deficient(xs, ys, p, half - 1):
        return half
    lo, hi = 0, half - 1
    if hi < 0:
        return 0
    # is_deficient is monotone; hi is known deficient.
    while lo < hi:
        mid = (lo + hi) // 2
        if is_deficient(xs, ys, p, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def main():
    curves = collect_curves()
    all_records = []
    hits = []
    curve_summaries = []
    total_non_small = 0
    global_min_deg = None
    global_max_gap = None
    verified_null_vectors = 0

    for c in curves:
        p, a, b, r, N = c["p"], c["a"], c["b"], c["r"], c["N"]
        xs = c["xvals"]
        half = N // 2
        small_limit = (N - 1) // 2
        threshold = half - TARGET_GAP
        deg_hist = {}
        min_deg_curve = None
        max_gap_curve = None
        count_ns = 0
        count_hits = 0
        curve_hits = []

        for n in range(1, N + 1):
            if n * n <= small_limit:
                continue
            count_ns += 1
            total_non_small += 1
            ys = sigma_values(xs, n, r, N)
            exact = exact_min_degree(xs, ys, p)
            gap = half - exact
            deg_hist[exact] = deg_hist.get(exact, 0) + 1
            if min_deg_curve is None or exact < min_deg_curve:
                min_deg_curve = exact
            if max_gap_curve is None or gap > max_gap_curve:
                max_gap_curve = gap
            if global_min_deg is None or exact < global_min_deg:
                global_min_deg = exact
            if global_max_gap is None or gap > global_max_gap:
                global_max_gap = gap
            rec = {
                "p": p, "a": a, "b": b, "r": r, "N": N, "n": n,
                "exact_deg": exact, "floor_N2": half, "gap": gap,
            }
            if exact <= threshold:
                # Independently verify an explicit null vector at exact.
                A, B = null_vector(xs, ys, p, exact)
                ok = True
                for i in range(N):
                    if eval_poly(A, xs[i], p) != (ys[i] * eval_poly(B, xs[i], p)) % p:
                        ok = False
                        break
                # Also verify exact minimality: full rank at exact-1 (if any).
                minimal_ok = True
                if exact > 0:
                    minimal_ok = not is_deficient(xs, ys, p, exact - 1)
                rec.update({
                    "below_threshold": True,
                    "null_witness_ok": ok,
                    "minimality_ok": minimal_ok,
                    "A_coeffs": A,
                    "B_coeffs": B,
                })
                if ok and minimal_ok:
                    verified_null_vectors += 1
                hits.append(rec)
                curve_hits.append(rec)
                count_hits += 1
            all_records.append(rec)

        curve_summaries.append({
            "p": p, "a": a, "b": b, "r": r, "t": c["t"], "N": N,
            "floor_N2": half, "threshold_deg": threshold,
            "non_small_scalars": count_ns,
            "hits": count_hits,
            "min_exact_deg": min_deg_curve,
            "max_gap": max_gap_curve,
            "degree_histogram": {str(k): v for k, v in sorted(deg_hist.items())},
        })

    hypothesis_supported = len(hits) > 0
    summary = {
        "task": "T-10337",
        "primes": PRIMES,
        "curves_tested": len(curves),
        "total_non_small_scalars": total_non_small,
        "target_gap": TARGET_GAP,
        "hits_count": len(hits),
        "hypothesis_supported": hypothesis_supported,
        "global_min_exact_deg": global_min_deg,
        "global_max_gap": global_max_gap,
        "verified_null_witnesses": verified_null_vectors,
        "curves": curve_summaries,
        "hits": hits,
        "all_exact_degrees": all_records,
    }
    print(json.dumps(summary, indent=1))
    compact = {
        "ok": True,
        "curves_tested": len(curves),
        "total_non_small_scalars": total_non_small,
        "hits_count": len(hits),
        "hypothesis_supported": hypothesis_supported,
        "global_min_exact_deg": global_min_deg,
        "global_max_gap": global_max_gap,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(compact))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
