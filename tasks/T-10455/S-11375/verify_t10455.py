"""T-10455: Additive energy and Cayley spectral-gap pseudorandomness of
x-coordinate interval subsets A_M on prime-order E(F_p) : y^2 = x^3 + x + b.

Pure-stdlib, deterministic verifier.  For each of 6 certified prime-order
curves it:
  (1) selects a=1 and minimal b>=1 with prime r=|E(F_p)|, r!=p;
  (2) builds A_M = {(x,y): 0<=x<M} with smallest M s.t. k=|A_M|>=2 floor(sqrt(r));
  (3) computes exact additive energy E_+(A_M) and normalized Cayley spectral
      radius Lambda(A_M);
  (4) checks r_{A+A}(O)=k and Parseval |E_+(A_M) - (1/r) sum_t lambda_t^4| < 1e-6;
  (5) compares against C=50 matched random symmetric controls (seed 20261230+p)
      and reports per-curve z-scores + Stouffer pooled scores.
Prints a compact JSON object on the final stdout line with {"ok": true}.
"""

import math
import random
import json
import sys

PRIMES = [503, 701, 907, 1103, 1301, 1511]
A_COEFF = 1  # curve coefficient a in y^2 = x^3 + a x + b
SEED_BASE = 20261230
C = 50
PARSEVAL_TOL = 1e-6
Z_BOUND = 3.0
POOLED_BOUND = 2.5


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


def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)  # 0, 1, or p-1


def curve_affine_points(p, a, b):
    """All affine points (x,y) on y^2 = x^3 + a x + b over F_p, lex order."""
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        else:
            if legendre(rhs, p) == 1:
                y = None
                for yy in range(p):
                    if (yy * yy) % p == rhs:
                        y = yy
                        break
                pts.append((x, y))
                pts.append((x, p - y))
    return pts


def point_add(P, Q, p, a):
    """Elliptic-curve addition; None = point at infinity O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(n, P, p, a):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = point_add(R, Q, p, a)
        Q = point_add(Q, Q, p, a)
        n >>= 1
    return R


def neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def select_curve(p):
    """Smallest b>=1 with nonsingular curve and prime order r != p."""
    b = 1
    while True:
        if (4 * A_COEFF * A_COEFF * A_COEFF + 27 * b * b) % p == 0:
            b += 1
            continue
        pts = curve_affine_points(p, A_COEFF, b)
        r = len(pts) + 1  # + O
        if is_prime(r) and r != p:
            return b, r, pts
        b += 1


def build_discrete_log_table(G, r, p, a):
    """Map each affine point P -> ell(P) in 1..r-1 with [ell(P)]G = P."""
    table = {}
    R = None
    for n in range(1, r):
        R = point_add(R, G, p, a)  # [n]G incrementally
        table[R] = n
    return table


def additive_energy(A, p, a):
    """Exact E_+(A) = sum_R r_{A+A}(R)^2, plus r_{A+A}(O)."""
    counts = {}
    for P1 in A:
        for P2 in A:
            R = point_add(P1, P2, p, a)
            counts[R] = counts.get(R, 0) + 1
    E = sum(v * v for v in counts.values())
    return E, counts.get(None, 0)


def cayley_spectral_radius(A, ell_table, r, p, a):
    """Lambda(A) = (1/k) max_{1<=t<=r-1} |lambda_t(A)|,
    lambda_t(A) = sum_{P in A} cos(2*pi*t*ell(P)/r)."""
    k = len(A)
    two_pi = 2.0 * math.pi
    maxabs = 0.0
    lambdas = [0.0] * r
    lambdas[0] = float(k)  # sum of cos(0) over k points
    for t in range(1, r):
        s = 0.0
        for P in A:
            s += math.cos(two_pi * t * ell_table[P] / r)
        lambdas[t] = s
        if abs(s) > maxabs:
            maxabs = abs(s)
    return maxabs / k, lambdas


def parseval_rhs(lambdas, r):
    return sum(v * v * v * v for v in lambdas) / r


def negation_pairs(pts, p):
    """Canonical list of negation pairs {P,-P} over affine points, lex order."""
    seen = set()
    pairs = []
    for P in pts:  # pts already lex order (x asc, y asc)
        if P in seen:
            continue
        N = neg(P, p)
        seen.add(P)
        seen.add(N)
        pairs.append((P, N))
    return pairs


def random_symmetric_subset(pairs, k, seed):
    """Choose k/2 distinct negation pairs without replacement; return set of k pts."""
    rng = random.Random(seed)
    shuffled = list(pairs)
    rng.shuffle(shuffled)
    need = k // 2
    B = set()
    for P, N in shuffled[:need]:
        B.add(P)
        B.add(N)
    return B


def analyze_curve(p):
    b, r, pts = select_curve(p)
    a = A_COEFF
    G = min(pts)  # lexicographically smallest affine point
    ell_table = build_discrete_log_table(G, r, p, a)
    target = 2 * math.isqrt(r)
    # smallest M with k = |{P: 0 <= x < M}| >= target
    by_x = {}
    for P in pts:
        by_x.setdefault(P[0], []).append(P)
    M = None
    k = 0
    acc = 0
    for x in sorted(by_x):
        acc += len(by_x[x])
        if acc >= target:
            M = x + 1  # need 0 <= x < M => M = x+1 includes this x
            k = acc
            break
    A_list = [P for P in pts if 0 <= P[0] < M]
    assert len(A_list) == k
    E, rO = additive_energy(A_list, p, a)
    Lambda, lambdas = cayley_spectral_radius(A_list, ell_table, r, p, a)
    pv = parseval_rhs(lambdas, r)
    parseval_ok = abs(E - pv) < PARSEVAL_TOL
    # controls: one RNG stream per curve seeded with 20261230 + p,
    # drawing C=50 independent permutations of the negation pairs.
    pairs = negation_pairs(pts, p)
    assert len(pairs) == (r - 1) // 2
    rng = random.Random(SEED_BASE + p)
    E_ctrl = []
    Lam_ctrl = []
    for i in range(C):
        shuffled = list(pairs)
        rng.shuffle(shuffled)
        need = k // 2
        B = set()
        for P, N in shuffled[:need]:
            B.add(P)
            B.add(N)
        Eb, _ = additive_energy(list(B), p, a)
        Lb, _ = cayley_spectral_radius(list(B), ell_table, r, p, a)
        E_ctrl.append(Eb)
        Lam_ctrl.append(Lb)
    mu_E = sum(E_ctrl) / C
    mu_L = sum(Lam_ctrl) / C
    # population std (ddof=0) to match verified D-09 convention
    var_E = sum((v - mu_E) ** 2 for v in E_ctrl) / C
    var_L = sum((v - mu_L) ** 2 for v in Lam_ctrl) / C
    sd_E = math.sqrt(var_E)
    sd_L = math.sqrt(var_L)
    z_E = (E - mu_E) / sd_E if sd_E > 0 else 0.0
    z_L = (Lambda - mu_L) / sd_L if sd_L > 0 else 0.0
    return {
        "p": p,
        "b": b,
        "r": r,
        "M": M,
        "k": k,
        "target": target,
        "G": G,
        "r_O": rO,
        "r_O_equals_k": rO == k,
        "E_plus": E,
        "Lambda": Lambda,
        "parseval_lhs": E,
        "parseval_rhs": pv,
        "parseval_diff": abs(E - pv),
        "parseval_ok": parseval_ok,
        "mu_E": mu_E,
        "sd_E": sd_E,
        "z_E": z_E,
        "mu_Lambda": mu_L,
        "sd_Lambda": sd_L,
        "z_Lambda": z_L,
        "E_ctrl": E_ctrl,
        "Lambda_ctrl": Lam_ctrl,
    }


def main():
    results = []
    for p in PRIMES:
        res = analyze_curve(p)
        results.append(res)
        print(f"p={p} b={res['b']} r={res['r']} M={res['M']} k={res['k']} "
              f"target={res['target']} rO={res['r_O']} rO==k={res['r_O_equals_k']} "
              f"E+={res['E_plus']} Lambda={res['Lambda']:.6f} "
              f"parseval_diff={res['parseval_diff']:.3e} ok={res['parseval_ok']} "
              f"z_E={res['z_E']:+.4f} z_L={res['z_Lambda']:+.4f}")

    zs_E = [res["z_E"] for res in results]
    zs_L = [res["z_Lambda"] for res in results]
    Z_E = sum(zs_E) / math.sqrt(6)
    Z_L = sum(zs_L) / math.sqrt(6)

    all_curves_ok = all(res["r_O_equals_k"] and res["parseval_ok"] for res in results)
    max_z_E = max(abs(z) for z in zs_E)
    max_z_L = max(abs(z) for z in zs_L)
    bounds = {
        "max_p_abs_z_E": max_z_E,
        "max_p_abs_z_Lambda": max_z_L,
        "abs_Z_E": abs(Z_E),
        "abs_Z_Lambda": abs(Z_L),
        "max_z_E_le_3": max_z_E <= Z_BOUND,
        "max_z_Lambda_le_3": max_z_L <= Z_BOUND,
        "abs_Z_E_le_2_5": abs(Z_E) <= POOLED_BOUND,
        "abs_Z_Lambda_le_2_5": abs(Z_L) <= POOLED_BOUND,
    }
    bounds["all_bounds_hold"] = all(bounds[k] for k in [
        "max_z_E_le_3", "max_z_Lambda_le_3",
        "abs_Z_E_le_2_5", "abs_Z_Lambda_le_2_5"])
    bounds["certification_ok"] = all_curves_ok

    print()
    print("Per-curve z_E:", [f"{z:+.4f}" for z in zs_E])
    print("Per-curve z_L:", [f"{z:+.4f}" for z in zs_L])
    print(f"Stouffer Z_E = {Z_E:+.6f}   Z_Lambda = {Z_L:+.6f}")
    print("Bounds:", json.dumps(bounds, indent=2))

    outcome = "supports" if (all_curves_ok and bounds["all_bounds_hold"]) else "refutes"
    print("VERDICT:", outcome)

    final = {
        "ok": True,
        "outcome": outcome,
        "curves": results,
        "Z_E": Z_E,
        "Z_Lambda": Z_L,
        "bounds": bounds,
        "certification_ok": all_curves_ok,
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(final))


if __name__ == "__main__":
    main()
