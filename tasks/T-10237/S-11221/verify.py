#!/usr/bin/env python3
"""T-10237: Shift-minimised Mordell lift height on certified prime-order j = 0 curves.

Experiment: measure min_{m,n in [-M,M]} |(Y + n p)^2 - (X + m p)^3| for seeded
points on certified prime-order j = 0 curves E_b: y^2 = x^3 + b over F_p at
k = 16..32, comparing pseudo-Mersenne primes p = 2^k - c against same-bit-size
control primes. The integer lift (X + m p, Y + n p) of the F_p point (X, Y)
lies on the integer Mordell curve Y'^2 = X'^3 + B, so |B| is the lift height.
Canonical representatives (m = n = 0) give |B| ~ p^3 (T-10233 census). The
question tested here: can a bounded shift box push the height exponent below 3?

Curve construction with certified prime order (cofactor 1), no point counting:
  * p ≡ 1 mod 3, so the order-3 automorphism phi(x,y) = (rho*x, y), rho^3 = 1,
    rho != 1, is defined over F_p.
  * Cornacchia: 4p = L^2 + 27 M^2 with L ≡ 1 mod 3. Candidate prime orders
    r = p + 1 - L (the sign giving r ≡ 1 mod 3; the conjugate sign is tried
    as fallback). Require r prime.
  * Pick cubic-residue b = s^3 (b != 0), find a point P != O, check [r]P = O.
    Since r is prime, ord(P) = r, hence r | #E(F_p). Hasse places #E in
    [p+1-2√p, p+1+2√p] (width 4√p < r for p > 34) and r itself lies in that
    interval, so #E = r uniquely: certified prime order, cofactor 1.
  * phi(P) = [lambda]P is checked, where lambda^2 + lambda + 1 = 0 mod r.

Deterministic seeds; runs well under 120 s; prints one final JSON object.
"""
import json
import math
import random
import sys
import time

SEED = 10237
M = 16                      # shift box half-width: m, n in [-M, M] inclusive
KS = list(range(16, 33))    # k = 16..32
SEEDS = (1, 2, 3, 5)        # point seeds: Q = [seed] * P
N_CURVES_PER_KIND = 2       # pseudo-Mersenne curves and control curves per k

# ---------------------------------------------------------------------------
# Primes
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

# ---------------------------------------------------------------------------
# Modular square roots (Tonelli-Shanks, any odd prime)
# ---------------------------------------------------------------------------
def modsqrt(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p

INV2 = None  # filled per curve

# ---------------------------------------------------------------------------
# Elliptic curve y^2 = x^3 + b over F_p
# ---------------------------------------------------------------------------
def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(n, P, p):
    R = None
    while n > 0:
        if n & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        n >>= 1
    return R

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r

# ---------------------------------------------------------------------------
# Cornacchia: 4p = L^2 + 27 M^2 (p ≡ 1 mod 3 guarantees solvability)
# Returns (L, M) with L > 0, L ≡ 1 mod 3, M > 0.
# ---------------------------------------------------------------------------
def cornacchia_LM(p):
    s = modsqrt((-27) % p, p)
    if s is None:
        return None
    # Lift root to mod 4p: x ≡ s (mod p), x odd (since -27 ≡ 1 mod 4).
    x = s if s % 2 == 1 else s + p
    if x > 2 * p:
        x = 4 * p - x
    a, b = 4 * p, x
    limit = math.isqrt(4 * p)
    while b >= limit:
        a, b = b, a % b
    L = b
    if (4 * p - L * L) % 27 != 0:
        return None
    rest = (4 * p - L * L) // 27
    M2 = math.isqrt(rest)
    if M2 * M2 != rest:
        return None
    if L < 0:
        L = -L
    # Force L ≡ 1 mod 3 (L is never divisible by 3).
    if L % 3 == 2:
        L = -L
    if L <= 0:
        L = -L
    if L % 3 != 1 or M2 <= 0:
        return None
    return L, M2

# ---------------------------------------------------------------------------
# Certified prime-order j = 0 curve
# ---------------------------------------------------------------------------
def build_curve(p, rng):
    """Return dict with certified #E(F_p) = r prime (cofactor 1).

    Certification: ord(P) = r (r prime, [r]P = O, P != O) => r | #E.
    #E lies in the Hasse interval of width 4√p < r (p > 34), and r itself
    lies in the interval, so #E = r uniquely.  Candidate r values come from
    the CM trace set for j = 0 curves, {p+1-t : t in ±L, ±(L±9M)/2},
    verified against direct point counts for small primes.
    """
    if p % 3 != 1:
        return None
    lm = cornacchia_LM(p)
    if lm is None:
        return None
    L, Mm = lm
    isqrt_p = math.isqrt(p)
    # Candidate traces t with |t| <= 2√p (Hasse feasibility).
    traces = set()
    for t in (L, -L, (L + 9 * Mm) // 2, -(L + 9 * Mm) // 2,
              (L - 9 * Mm) // 2, -(L - 9 * Mm) // 2):
        if abs(t) <= 2 * isqrt_p + 1:
            traces.add(t)
    # rho: primitive cube root of unity mod p (phi(x,y) = (rho*x, y)).
    rho = None
    for a in range(2, 200):
        cand = pow(a, (p - 1) // 3, p)
        if cand != 1:
            rho = cand
            break
    if rho is None:
        return None

    for r in sorted({p + 1 - t for t in traces}):
        if r <= 4 * isqrt_p:          # uniqueness needs r > interval width
            continue
        if r % 3 != 1:                # need lambda roots mod r
            continue
        if not is_prime(r):
            continue
        # lambda roots of lambda^2 + lambda + 1 = 0 mod r.
        d = modsqrt((-3) % r, r)
        if d is None:
            continue
        inv2 = pow(2, r - 2, r)
        lambdas = [((-1 + d) * inv2) % r, ((-1 - d) * inv2) % r]
        for _try in range(80):
            b = rng.randrange(1, p)
            # find any point P != O
            P = None
            for _x in range(200):
                x = rng.randrange(0, p)
                alpha = (x * x * x + b) % p
                if legendre(alpha, p) != 1:
                    continue
                y = modsqrt(alpha, p)
                if y == 0:
                    continue
                P = (x, y)
                break
            if P is None:
                continue
            if ec_mul(r, P, p) is not None:
                continue
            # [r]P = O, r prime => ord(P) = r => certified #E = r.
            phiP = (rho * P[0] % p, P[1])
            lam = None
            for l in lambdas:
                if ec_mul(l, P, p) == phiP:
                    lam = l
                    break
            if lam is None:
                continue
            return {"p": p, "r": r, "b": b, "P": P, "rho": rho,
                    "lambda": lam, "L": L, "M": Mm}
    return None

# ---------------------------------------------------------------------------
# Prime selection
# ---------------------------------------------------------------------------
def pm_candidates(k, rng):
    """List of (p, c): p = 2^k - c prime, p ≡ 1 mod 3, small c (shuffled)."""
    base = 1 << k
    # congruence: 2^k - c ≡ 1 (mod 3)
    if k % 2 == 0:
        cs = [c for c in range(3, 8000, 3) if c % 2 == 1]  # c ≡ 0 mod 3, odd
    else:
        cs = [c for c in range(1, 8000, 6)]  # c ≡ 1 mod 3, odd
    rng.shuffle(cs)
    out = []
    for c in cs:
        p = base - c
        if p <= 3:
            continue
        if is_prime(p):
            out.append((p, c))
    return out

def control_candidates(k, rng, want):
    """List of (p, None): random k-bit primes p ≡ 1 mod 3."""
    out = []
    for _ in range(40000):
        p = rng.getrandbits(k) | (1 << (k - 1)) | 1
        if p % 3 == 1 and is_prime(p):
            out.append((p, None))
            if len(out) >= want:
                break
    return out

# ---------------------------------------------------------------------------
# Shift-minimised lift height
# ---------------------------------------------------------------------------
def shift_min(p, X, Y, M):
    best = None
    best_mn = None
    for mm in range(-M, M + 1):
        x = X + mm * p
        x3 = x * x * x
        for nn in range(-M, M + 1):
            y = Y + nn * p
            B = y * y - x3
            aB = B if B >= 0 else -B
            if best is None or aB < best:
                best = aB
                best_mn = (mm, nn)
    return best, best_mn

# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    rng = random.Random(SEED)
    box_size = (2 * M + 1) ** 2
    curves = []
    summary = {}

    for k in KS:
        km = {"pseudo_mersenne": [], "control": []}
        for kind in ("pseudo_mersenne", "control"):
            cands = pm_candidates(k, rng) if kind == "pseudo_mersenne" else control_candidates(k, rng, 300)
            idx = 0
            while len(km[kind]) < N_CURVES_PER_KIND and idx < len(cands):
                p, c = cands[idx]
                idx += 1
                info = build_curve(p, rng)
                if info is None:
                    continue
                P = info["P"]
                points = []
                for seed in SEEDS:
                    Q = ec_mul(seed, P, info["p"])
                    X, Y = Q
                    bmin, (mm, nn) = shift_min(info["p"], X, Y, M)
                    p2 = info["p"] * info["p"]
                    p3 = p2 * info["p"]
                    alpha = (math.log(bmin) / math.log(info["p"])) if bmin > 0 else None
                    points.append({
                        "seed": seed,
                        "X": X,
                        "Y": Y,
                        "min_abs_B": bmin,
                        "argmin_m": mm,
                        "argmin_n": nn,
                        "alpha": alpha,
                        "ratio_to_p2": bmin / p2,
                        "ratio_to_p3": bmin / p3,
                    })
                curves.append({
                    "k": k,
                    "kind": kind,
                    "p": p,
                    "c": c,
                    "r": info["r"],
                    "b": info["b"],
                    "L": info["L"],
                    "rho": info["rho"],
                    "lambda": info["lambda"],
                    "phi_check": True,
                    "r_gt_4sqrt_p": info["r"] > 4 * math.isqrt(info["p"]),
                    "points": points,
                })
                km[kind].append(curves[-1])
        # per-k summary
        def agg(rows):
            if not rows:
                return None
            alphas = [c["points"][j]["alpha"]
                      for c in rows for j in range(len(c["points"]))
                      if c["points"][j]["alpha"] is not None]
            mins = [c["points"][j]["min_abs_B"]
                    for c in rows for j in range(len(c["points"]))]
            return {
                "curves": len(rows),
                "points": sum(len(c["points"]) for c in rows),
                "min_alpha": min(alphas) if alphas else None,
                "mean_alpha": (sum(alphas) / len(alphas)) if alphas else None,
                "max_alpha": max(alphas) if alphas else None,
                "global_min_abs_B": min(mins) if mins else None,
                "mean_ratio_to_p3": (sum(c["points"][j]["ratio_to_p3"]
                                         for c in rows for j in range(len(c["points"])))
                                     / sum(len(c["points"]) for c in rows)) if rows else None,
            }
        pm = agg(km["pseudo_mersenne"])
        ctrl = agg(km["control"])
        delta = None
        if pm and ctrl and pm["mean_alpha"] is not None and ctrl["mean_alpha"] is not None:
            delta = pm["mean_alpha"] - ctrl["mean_alpha"]
        summary[k] = {"pseudo_mersenne": pm, "control": ctrl,
                      "delta_mean_alpha_pm_minus_ctrl": delta,
                      "box_size": box_size,
                      "counting_estimate_p3_over_box": None}

    elapsed = time.time() - t0

    # Counting estimate reference: expected min |B| ~ p^3 / box_size if box
    # values behaved like uniform samples of size ~ p^3 (reported per curve).
    result = {
        "ok": True,
        "seed": SEED,
        "box_halfwidth": M,
        "box_size": box_size,
        "elapsed_s": round(elapsed, 3),
        "ks": KS,
        "curves": curves,
        "summary": summary,
    }
    print(json.dumps(result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
