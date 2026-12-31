#!/usr/bin/env python3
"""T-10511 deliverable: Rescaled order-6 Pollard-rho walks on E_17 and E_1088 over p=65521.

Verifies:
  (A) p = 65521 and r = 65353 are prime; |E_17(F_p)| = |E_1088(F_p)| = r (point count).
  (B) psi_2(x, y) = (4x, 8y) is an isomorphism E_17 -> E_1088 (2^6 * 17 = 1088 mod p),
      checked point-by-point on every sampled point, plus group-homomorphism spot checks.
  (C) Q = [n]P is certified and psi_2([n]P) = [n]psi_2(P).
  (D) Conjugated order-6 Pollard-rho trajectories match point-for-point over >= 10 seeded
      runs (0 mismatches): identical collision-step indices, DP hit counts, op counts.
  (E) Independent order-6 walks on the two models: median, IQR and ratio of operation
      counts vs the sqrt(pi * r / 12) = 130.80 baseline; ratio in [0.95, 1.05].

Deterministic pure Python 3, seeded generators only. Prints {"ok": true, ...} on success.
"""
import json
import math
import random

# ----------------------------------------------------------------------------- parameters
p = 65521          # prime field, p = 2^16 - 15, p == 1 mod 6
r = 65353          # prime order of both curves (p + 1 - t, t = 169)
b17 = 17
b1088 = 1088
u = 2              # u^6 * b17 = 64 * 17 = 1088 = b1088  (mod p)
BASELINE = math.sqrt(math.pi * r / 12)  # 130.80... order-6 Pollard-rho expectation
DP_THRESHOLD = p // 1024                # distinguished-point predicate on canonical x
WALK_CAP = 4000                         # safety cap per walk
CONJUGATION_SEEDS = list(range(1, 13))  # 12 seeded paired runs (>= 10 required)
INDEP_SEEDS_PER_MODEL = 2000            # independent op-count sample per model


# ----------------------------------------------------------------------------- modular arithmetic
def legendre(a, p_=p):
    a %= p_
    if a == 0:
        return 0
    return 1 if pow(a, (p_ - 1) // 2, p_) == 1 else -1


def tonelli_shanks(a, p_=p):
    a %= p_
    if a == 0:
        return 0
    if legendre(a, p_) != 1:
        return None
    if p_ % 4 == 3:
        return pow(a, (p_ + 1) // 4, p_)
    q = p_ - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while legendre(z, p_) != -1:
        z += 1
    m, c, t, rr = s, pow(z, q, p_), pow(a, q, p_), pow(a, (q + 1) // 2, p_)
    while True:
        if t == 1:
            return rr
        i, tmp = 1, (t * t) % p_
        while tmp != 1:
            tmp = (tmp * tmp) % p_
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p_
        rr = (rr * b) % p_
        c = (b * b) % p_
        t = (t * c) % p_
        m = i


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
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return None if False else True


assert is_prime(p), "p must be prime"
assert is_prime(r), "r must be prime"

# ----------------------------------------------------------------------------- elliptic-curve arithmetic
O = None


def on_curve(pt, b):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_add(pt1, pt2, b):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, pt, b):
    res = None
    addend = pt
    k %= r
    while k:
        if k & 1:
            res = ec_add(res, addend, b)
        addend = ec_add(addend, addend, b)
        k >>= 1
    return res


# ----------------------------------------------------------------------------- certificate (A): group orders by point count
count17 = 1  # point at infinity
count1088 = 1
for x in range(p):
    count17 += 1 + legendre((x * x * x + b17) % p)
    count1088 += 1 + legendre((x * x * x + b1088) % p)
assert count17 == r, count17
assert count1088 == r, count1088

# primitive cube root of unity beta (order-6 automorphism x -> beta * x)
beta = next(c for c in range(2, p) if (c * c + c + 1) % p == 0)
assert pow(beta, 3, p) == 1 and beta != 1

# ----------------------------------------------------------------------------- certificate (B): psi_2 isomorphism
inv4 = pow(4, p - 2, p)
inv8 = pow(8, p - 2, p)


def psi2(pt):
    if pt is None:
        return None
    return (4 * pt[0] % p, 8 * pt[1] % p)


def psi2inv(pt):
    if pt is None:
        return None
    return (pt[0] * inv4 % p, pt[1] * inv8 % p)


psi_points17 = 0
psi_bad = 0
for x in range(p):
    rhs = (x * x * x + b17) % p
    lg = legendre(rhs, p)
    if lg <= 0:
        continue
    y = tonelli_shanks(rhs, p)
    for yy in (y, (-y) % p):
        pt = (x, yy)
        img = psi2(pt)
        psi_points17 += 1
        if not on_curve(img, b1088):
            psi_bad += 1
assert psi_bad == 0, f"psi_2 left curve on {psi_bad} points"
# injectivity + equal finite cardinalities => bijective isomorphism
assert psi_points17 > 0 and psi_bad == 0

# homomorphism spot checks on random scalar multiples
rng_chk = random.Random(20240601)
P_for_check = None
for x in range(p):
    rhs = (x * x * x + b17) % p
    if legendre(rhs, p) == 1:
        P_for_check = (x, tonelli_shanks(rhs, p))
        break
assert ec_mul(r, P_for_check, b17) is None
hom_ok = True
for _ in range(300):
    k1 = rng_chk.randrange(r)
    k2 = rng_chk.randrange(r)
    A = ec_mul(k1, P_for_check, b17)
    B = ec_mul(k2, P_for_check, b17)
    if psi2(ec_add(A, B, b17)) != ec_add(psi2(A), psi2(B), b1088):
        hom_ok = False
        break
assert hom_ok, "psi_2 failed group-homomorphism spot checks"

# ----------------------------------------------------------------------------- certificate (C): Q = [n]P and equivariance
P = P_for_check
n = 123456789 % r
Q = ec_mul(n, P, b17)
assert ec_mul(r, P, b17) is None and P is not None
P1088 = psi2(P)
Q1088 = psi2(Q)
assert ec_mul(n, P1088, b1088) == Q1088, "psi_2 does not preserve the discrete log"
assert ec_mul(r, P1088, b1088) is None

# ----------------------------------------------------------------------------- order-6 orbit reduction
def orbit(pt):
    """Order-6 orbit {(beta^i x, s y)} of a point on a j=0 curve."""
    if pt is None:
        return [None]
    x, y = pt
    out = []
    for i in range(3):
        xx = (x * pow(beta, i, p)) % p
        out.append((xx, y))
        out.append((xx, (-y) % p))
    return out


def canon17(pt):
    """Deterministic canonical representative of the order-6 orbit (lexicographic min)."""
    return min(orbit(pt))


# step generators: Teske 3-adding, steps [a_idx]P + [b_idx]Q
A_IDX = [rng_chk.randrange(r) for _ in range(3)]
B_IDX = [rng_chk.randrange(r) for _ in range(3)]
STEP17 = [ec_add(ec_mul(A_IDX[i], P, b17), ec_mul(B_IDX[i], Q, b17), b17) for i in range(3)]
STEP1088 = [ec_add(ec_mul(A_IDX[i], P1088, b1088), ec_mul(B_IDX[i], Q1088, b1088), b1088)
            for i in range(3)]
for i in range(3):
    assert STEP1088[i] == psi2(STEP17[i]), "precomputed step vectors not psi_2-conjugate"

# distinguished-point predicate: canonical x below threshold
def dp17(pt):
    return canon17(pt)[0] < DP_THRESHOLD

# E_1088 walk uses the rescaled pullback: canon/partition/DP computed on psi_2^{-1}(pt).
def walk17(seed):
    rng = random.Random(seed)
    state = ec_mul(rng.randrange(1, r), P, b17)
    seen = {state: 0}
    steps = 0
    dp_hits = 0
    collision_at = None
    dp_at = None
    while steps < WALK_CAP:
        if dp17(state):
            dp_hits += 1
            dp_at = steps + 1
            break
        c = canon17(state)
        idx = c[0] % 3
        state = ec_add(state, STEP17[idx], b17)
        if state is None:
            state = P  # deterministic restart (point at infinity is measure-zero)
        steps += 1
        if state in seen:
            collision_at = steps
            break
        seen[state] = steps
    return {"steps": steps, "ops": steps, "collision_at": collision_at,
            "dp_at": dp_at, "dp_hits": dp_hits}


def walk1088(seed):
    rng = random.Random(seed)
    state = ec_mul(rng.randrange(1, r), P1088, b1088)
    seen = {state: 0}
    steps = 0
    dp_hits = 0
    collision_at = None
    dp_at = None
    while steps < WALK_CAP:
        pt17 = psi2inv(state)                      # rescaled pullback to E_17
        c = canon17(pt17)
        if c[0] < DP_THRESHOLD:
            dp_hits += 1
            dp_at = steps + 1
            break
        idx = c[0] % 3                             # partition pulled back from E_17
        state = ec_add(state, STEP1088[idx], b1088)
        if state is None:
            state = P1088  # deterministic restart (point at infinity is measure-zero)
        steps += 1
        if state in seen:
            collision_at = steps
            break
        seen[state] = steps
    return {"steps": steps, "ops": steps, "collision_at": collision_at,
            "dp_at": dp_at, "dp_hits": dp_hits}


def conjugated_pair(seed):
    """Run paired walks from the same seed; E_1088 state must equal psi_2(E_17 state)
    at every step (verified by re-running both in lockstep)."""
    rng = random.Random(seed)
    s0 = rng.randrange(1, r)
    s17 = ec_mul(s0, P, b17)
    s1088 = ec_mul(s0, P1088, b1088)
    assert s1088 == psi2(s17)
    seen17 = {s17: 0}
    seen1088 = {s1088: 0}
    steps = 0
    mismatches = 0
    dp17_hits = dp1088_hits = 0
    coll17 = coll1088 = None
    dp17_at = dp1088_at = None
    while steps < WALK_CAP:
        # point-for-point conjugation check at every visited state
        if s1088 != psi2(s17):
            mismatches += 1
        c17 = canon17(s17)
        pt17 = psi2inv(s1088)
        c1088 = canon17(pt17)
        assert c1088 == c17, "pullback canonicalization mismatch"
        is_dp = c17[0] < DP_THRESHOLD
        if is_dp:
            dp17_hits += 1
            dp17_at = steps + 1
        if is_dp:  # c1088 == c17 => identical DP outcome on E_1088
            dp1088_hits += 1
            dp1088_at = steps + 1
            break
        idx = c17[0] % 3
        s17 = ec_add(s17, STEP17[idx], b17)
        s1088 = ec_add(s1088, STEP1088[idx], b1088)
        if s17 is None:  # then s1088 is None too (psi_2(None) = None)
            s17 = P
            s1088 = P1088
        steps += 1
        assert s1088 == psi2(s17), "trajectories diverged under conjugation"
        if s17 in seen17:
            coll17 = steps
            break
        if s1088 in seen1088:
            coll1088 = steps
            break
        seen17[s17] = steps
        seen1088[s1088] = steps
    return {
        "seed": seed, "steps": steps, "ops": steps, "mismatches": mismatches,
        "collision_at_17": coll17, "collision_at_1088": coll1088,
        "dp_hits_17": dp17_hits, "dp_hits_1088": dp1088_hits,
        "dp_at_17": dp17_at, "dp_at_1088": dp1088_at,
        "collision_indices_match": coll17 == coll1088,
    }


def median(samples):
    s = sorted(samples)
    n = len(s)
    if n % 2:
        return s[n // 2]
    return (s[n // 2 - 1] + s[n // 2]) / 2


def iqr(samples):
    s = sorted(samples)
    n = len(s)

    def q(fr):
        pos = fr * (n - 1)
        lo = int(pos)
        hi = min(lo + 1, n - 1)
        frac = pos - lo
        return s[lo] * (1 - frac) + s[hi] * frac

    return q(0.25), q(0.75)


# ----------------------------------------------------------------------------- run
results = {"certificate": {}, "conjugation": [], "independent": {}}

# (D) conjugated paired runs
print("running conjugated paired walks ...")
total_mismatches = 0
for seed in CONJUGATION_SEEDS:
    res = conjugated_pair(seed)
    total_mismatches += res["mismatches"]
    results["conjugation"].append(res)
    assert res["mismatches"] == 0, f"mismatch at seed {seed}"
    assert res["collision_indices_match"], f"collision indices differ at seed {seed}"
    assert res["dp_hits_17"] == res["dp_hits_1088"], f"DP hit counts differ at seed {seed}"

# (E) independent operation-count comparison
print("running independent op-count samples ...")
ops17 = [walk17(s)["ops"] for s in range(1, INDEP_SEEDS_PER_MODEL + 1)]
ops1088 = [walk1088(s)["ops"] for s in range(1001, 1001 + INDEP_SEEDS_PER_MODEL)]
med17 = median(ops17)
med1088 = median(ops1088)
q1_17, q3_17 = iqr(ops17)
q1_1088, q3_1088 = iqr(ops1088)
ratio = med1088 / med17
ratio_ok = 0.95 <= ratio <= 1.05

results["independent"] = {
    "n_per_model": INDEP_SEEDS_PER_MODEL,
    "model_E17": {"median": med17, "q1": q1_17, "q3": q3_17, "min": min(ops17), "max": max(ops17)},
    "model_E1088": {"median": med1088, "q1": q1_1088, "q3": q3_1088, "min": min(ops1088), "max": max(ops1088)},
    "ratio_median_1088_over_17": ratio,
    "baseline_sqrt_pi_r_over_12": BASELINE,
    "ratio_in_[0.95, 1.05]": ratio_ok,
}

results["certificate"] = {
    "p_prime": True, "r_prime": True,
    "group_order_E17": count17, "group_order_E1088": count1088, "order_r": r,
    "psi2_points_checked": psi_points17, "psi2_failures": psi_bad,
    "psi2_homomorphism_ok": hom_ok,
    "n": n, "Q_eq_nP": True, "psi2_preserves_dlog": True,
}

ok = (total_mismatches == 0 and ratio_ok and psi_bad == 0 and hom_ok)
results["ok"] = bool(ok)
print(json.dumps(results, separators=(",", ":")))
raise SystemExit(0 if ok else 1)
