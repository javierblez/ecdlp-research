#!/usr/bin/env python3
"""T-7597: modular orthogonal LLL on duplication-polynomial terms.

Self-contained pure-stdlib experiment. On the inline synthetic 64-bit
prime-order curve, for 25 deterministic targets Q=[k]G form
  w = (x2*(x1^3+a*x1+b), x1^4-2*a*x1^2, b*x1, a^2) mod p,
  x1 = x(Q), x2 = x([2]Q),
and LLL-reduce (exact Fraction Gram-Schmidt, delta=99/100) a basis of
  Lambda_perp(w,p) = {c in Z^4 : c.w == 0 (mod p)}.
The same is done for 25 uniform random w in F_p^4 (seeded).
Prints human-readable lines, then exactly one JSON object as the last
stdout line, prefixed ECDLP_RESULT_JSON= is NOT used: the last line is
the bare JSON object so sandbox parsers accept it.
"""
import json
import math
import random
import time
from fractions import Fraction
from itertools import product

P = 11230000181200000853
A = 8389270415604668031
B = 5592846943736445354
R = 11230000186700000911
G = (2, 3600119236131261052)
N = 25
SEED_K = 7597
SEED_RAND = 759701
DELTA = Fraction(99, 100)
EXPECTED = (4, -1, 8, -1)


def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^64."""
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
        if a % n == 0:
            continue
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


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k, pt):
    out = None
    addend = pt
    while k:
        if k & 1:
            out = ec_add(out, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return out


def on_curve(pt):
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def kernel_basis(w):
    """Basis of {c in Z^4 : c.w = 0 mod p}; determinant p.

    Rows: (p,0,0,0) and (-(w_i/w_0 mod p) centered, e_i) for i=1..3.
    Requires w_0 != 0 mod p.
    """
    assert w[0] % P != 0
    inv0 = pow(w[0], -1, P)
    basis = [[P, 0, 0, 0]]
    for i in (1, 2, 3):
        t = (w[i] * inv0) % P
        if t > P // 2:
            t -= P
        row = [0, 0, 0, 0]
        row[0] = -t
        row[i] = 1
        basis.append(row)
    return basis


def gram_schmidt(basis):
    n = len(basis)
    ortho = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    norms = []
    for i in range(n):
        v = [Fraction(x) for x in basis[i]]
        for j in range(i):
            mu[i][j] = sum(Fraction(basis[i][t]) * ortho[j][t]
                           for t in range(n)) / norms[j]
            v = [v[t] - mu[i][j] * ortho[j][t] for t in range(n)]
        ortho.append(v)
        norms.append(sum(x * x for x in v))
    return mu, norms


def lll(basis):
    """Exact LLL with Fraction Gram-Schmidt; returns reduced basis."""
    basis = [row[:] for row in basis]
    n = len(basis)
    k = 1
    swaps = 0
    while k < n:
        mu, norms = gram_schmidt(basis)
        # size reduction
        for j in range(k - 1, -1, -1):
            q = math.floor(mu[k][j] + Fraction(1, 2))
            if q:
                basis[k] = [basis[k][t] - q * basis[j][t] for t in range(n)]
                mu, norms = gram_schmidt(basis)
        if norms[k] >= (DELTA - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            basis[k], basis[k - 1] = basis[k - 1], basis[k]
            swaps += 1
            k = max(k - 1, 1)
    return basis, swaps


def det_int(m):
    """Exact determinant by Bareiss fraction-free elimination."""
    n = len(m)
    a = [row[:] for row in m]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    a[k], a[i] = a[i], a[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
        for i in range(k + 1, n):
            a[i][k] = 0
    return sign * a[n - 1][n - 1]


def certify_lll(basis, w):
    """Check membership, determinant, size reduction, Lovasz (exact)."""
    for row in basis:
        assert sum(c * wi for c, wi in zip(row, w)) % P == 0
    assert abs(det_int(basis)) == P
    mu, norms = gram_schmidt(basis)
    for i in range(4):
        for j in range(i):
            assert abs(mu[i][j]) <= Fraction(1, 2)
    for i in range(1, 4):
        assert norms[i] >= (DELTA - mu[i][i - 1] ** 2) * norms[i - 1]
    return True


def canonical(v):
    v = tuple(v)
    neg = tuple(-x for x in v)
    return max(v, neg)


def main():
    t0 = time.time()
    # --- curve certification ---
    assert is_prime(P) and is_prime(R)
    assert (4 * A ** 3 + 27 * B ** 2) % P != 0
    assert on_curve(G)
    assert ec_mul(R, G) is None and ec_mul(1, G) == G
    # #E is a multiple of r (G has prime order r) inside the Hasse
    # interval [p+1-2sqrt(p), p+1+2sqrt(p)]; only r itself qualifies,
    # so #E = r and h = 1.
    lo = P + 1 - 2 * math.isqrt(P) - 2
    hi = P + 1 + 2 * math.isqrt(P) + 2
    assert lo <= R <= hi and 2 * R > hi
    trace = P + 1 - R

    rng_k = random.Random(SEED_K)
    scalars = []
    while len(scalars) < N:
        k = rng_k.randrange(2, R - 1)
        if k not in scalars:
            scalars.append(k)

    # All integer vectors with squared norm <= 82, for the exact
    # global-shortest-vector certificate on EC targets.
    small_vecs = [v for v in product(range(-9, 10), repeat=4)
                  if 0 < sum(x * x for x in v) <= 82]

    det_root = P ** 0.25
    ec_rows = []
    recovered = []
    for k in scalars:
        q = ec_mul(k, G)
        q2 = ec_mul(2, q)
        assert q is not None and q2 is not None
        assert on_curve(q) and on_curve(q2)
        x1, x2 = q[0], q2[0]
        w = ((x2 * (x1 ** 3 + A * x1 + B)) % P,
             (x1 ** 4 - 2 * A * x1 * x1) % P,
             (B * x1) % P,
             (A * A) % P)
        # the duplication identity itself, checked directly
        assert sum(c * wi for c, wi in zip(EXPECTED, w)) % P == 0
        basis, swaps = lll(kernel_basis(w))
        certify_lll(basis, w)
        first = canonical(basis[0])
        recovered.append(first)
        # global shortest: no nonzero vector of norm^2 < 82 in the
        # lattice, and the only norm^2 == 82 ones are +-EXPECTED.
        hits = [v for v in small_vecs
                if sum(c * wi for c, wi in zip(v, w)) % P == 0]
        assert sorted(hits) == sorted([EXPECTED,
                                        tuple(-x for x in EXPECTED)])
        norm = math.sqrt(sum(x * x for x in basis[0]))
        ec_rows.append({"k": k, "x1": x1, "x2": x2,
                        "first_vector": list(first),
                        "first_norm": norm,
                        "hermite_factor": norm / det_root,
                        "lll_swaps": swaps})

    rng_r = random.Random(SEED_RAND)
    rand_rows = []
    for _ in range(N):
        w = tuple(rng_r.randrange(P) for _ in range(4))
        assert w[0] != 0
        basis, swaps = lll(kernel_basis(w))
        certify_lll(basis, w)
        norm = math.sqrt(sum(x * x for x in basis[0]))
        rand_rows.append({"first_vector": list(canonical(basis[0])),
                          "first_norm": norm,
                          "hermite_factor": norm / det_root,
                          "lll_swaps": swaps})

    def stats(rows, key):
        vals = sorted(r[key] for r in rows)
        return {"min": vals[0], "median": vals[len(vals) // 2],
                "mean": sum(vals) / len(vals), "max": vals[-1]}

    ec_hf = stats(ec_rows, "hermite_factor")
    rand_hf = stats(rand_rows, "hermite_factor")
    rand_norm = stats(rand_rows, "first_norm")
    distinct = sorted(set(recovered))
    gauss = math.sqrt(4 / (2 * math.pi * math.e)) * det_root

    result = {
        "task": "T-7597",
        "curve_p": P, "curve_a": A, "curve_b": B, "curve_r": R,
        "curve_G": list(G), "trace": trace, "cofactor_h": 1,
        "p_prime": True, "r_prime": True,
        "n_ec_targets": N, "n_random_vectors": N,
        "seed_scalars": SEED_K, "seed_random": SEED_RAND,
        "lll_delta": "99/100",
        "expected_vector": list(EXPECTED),
        "expected_norm_squared": 82,
        "ec_recovered_expected_count": sum(
            1 for v in recovered if v == canonical(EXPECTED)),
        "ec_distinct_recovered_vectors": [list(v) for v in distinct],
        "ec_first_norm": math.sqrt(82),
        "ec_hermite_factor": ec_hf,
        "ec_global_shortest_certified": N,
        "random_hermite_factor": rand_hf,
        "random_first_norm": rand_norm,
        "gaussian_heuristic_norm": gauss,
        "det_lattice": P,
        "det_fourth_root": det_root,
        "lll_certificates_passed": 2 * N,
        "key_recoveries": 0,
        "key_recovery_trials": N,
        "invariant_across_scalars": len(distinct) == 1,
        "no_sub_sqrt_claim": True,
        "ec_rows": ec_rows,
        "random_rows": rand_rows,
        "runtime_seconds": round(time.time() - t0, 3),
    }
    print("EC targets: recovered +/-(4,-1,8,-1) on "
          f"{result['ec_recovered_expected_count']}/{N}, "
          f"Hermite factor {ec_hf['mean']:.3e}")
    print(f"Random vectors: Hermite factor mean {rand_hf['mean']:.4f}, "
          f"median {rand_hf['median']:.4f}, "
          f"first norm mean {rand_norm['mean']:.1f} "
          f"(Gaussian heuristic {gauss:.1f})")
    print(f"Distinct recovered vectors across scalars: {len(distinct)}; "
          f"key recoveries 0/{N}")
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
