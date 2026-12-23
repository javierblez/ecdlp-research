#!/usr/bin/env python3
"""T-7422: 500-target variance-stabilized B=12, k=3 finite-B C3-orbit
target scaling on six synthetic prime-order j=0 curves.

Pure Python stdlib, fully deterministic, written from scratch for this task.
Prints ECDLP_RESULT_JSON {...} as the last line.
"""
import json
import math
import random
from itertools import combinations

CURVES = [  # (p, b, r) as stated in the task
    (64693, 2, 64237),
    (44563, 7, 44647),
    (105619, 3, 106243),
    (106921, 7, 106681),
    (140593, 7, 139921),
    (255097, 5, 255763),
]
B = 12
K = 3
TARGETS_PER_CURVE = 500
PREDICTION_NUM = math.comb(3 * B, K)   # 7140
PREDICTION_DEN = math.comb(B, K)       # 220
PREDICTION = PREDICTION_NUM / PREDICTION_DEN


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    f = 3
    while f * f <= n:
        if n % f == 0:
            return False
        f += 2
    return True


def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)


def tonelli(a, p):
    """sqrt(a) mod prime p, or None if non-residue. a != 0."""
    a %= p
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, bb * bb % p, t * bb * bb % p, r * bb % p
    return r


# --- elliptic curve y^2 = x^3 + b over F_p; point = (x, y) or None (infinity)
def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(n, P, p):
    R = None
    while n:
        if n & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        n >>= 1
    return R


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def lift(x, b, p):
    """Point with x-coordinate x (smaller y), or None if x does not lift."""
    rhs = (x * x * x + b) % p
    if rhs == 0:
        return (x, 0)
    y = tonelli(rhs, p)
    if y is None:
        return None
    return (x, min(y, p - y))


def bsgs(P, Q, r, p):
    """Solve [n]P = Q, 0 <= n < r, r prime."""
    m = math.isqrt(r) + 1
    table = {}
    cur = None
    for j in range(m):
        table.setdefault(cur, j)
        cur = ec_add(cur, P, p)
    step = ec_neg(ec_mul(m, P, p), p)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            n = i * m + table[cur]
            if n < r and ec_mul(n, P, p) == Q:
                return n
        cur = ec_add(cur, step, p)
    return None


def certify_curve(p, b, r):
    assert is_prime(p) and is_prime(r), "p and r must be prime"
    assert p % 3 == 1
    # Hasse: #E in [(sqrt(p)-1)^2, (sqrt(p)+1)^2]; a point of order r forces
    # r | #E, and 2r above the interval forces #E = r.
    assert (math.isqrt(p) + 1) ** 2 < 2 * r
    assert (math.isqrt(p) - 1) ** 2 <= r <= (math.isqrt(p) + 2) ** 2
    P = None
    x = 0
    while P is None:
        cand = lift(x, b, p)
        if cand is not None and cand[1] != 0 and ec_mul(r, cand, p) is None:
            P = cand
        x += 1
    omega = None
    a = 2
    while omega is None:
        w = pow(a, (p - 1) // 3, p)
        if w != 1:
            omega = w
        a += 1
    assert (omega * omega + omega + 1) % p == 0
    phi_P = (omega * P[0] % p, P[1])
    lam = bsgs(P, phi_P, r, p)
    assert lam is not None and (lam * lam + lam + 1) % r == 0
    return P, omega, lam


def build_fx(rng, b, p):
    xs, seen = [], set()
    while len(xs) < B:
        x = rng.randrange(1, p)
        if x in seen or lift(x, b, p) is None:
            continue
        seen.add(x)
        xs.append(x)
    return xs


def build_fu(rng, b, p, omega):
    xs, seen = [], set()
    orbits = 0
    while orbits < B:
        x = rng.randrange(1, p)
        orbit = [x, omega * x % p, omega * omega % p * x % p]
        if any(o in seen for o in orbit) or lift(x, b, p) is None:
            continue
        seen.update(orbit)
        xs.extend(orbit)
        orbits += 1
    return xs


def count_mitm(points, targets, p):
    """Signed pair-sum MITM count of unordered distinct-x-class triples.

    points: one representative point per x-class (signs handled explicitly).
    Returns (hits, verifications, failed, repeated_rejected, trivial).
    """
    pair_table = {}
    for i, j in combinations(range(len(points)), 2):
        for si in (1, -1):
            Pi = points[i] if si == 1 else ec_neg(points[i], p)
            for sj in (1, -1):
                Pj = points[j] if sj == 1 else ec_neg(points[j], p)
                pair_table.setdefault(ec_add(Pi, Pj, p), []).append((i, j, si, sj))
    hits = verifications = failed = repeated = trivial = 0
    for R in targets:
        found = set()
        for k in range(len(points)):
            for sk in (1, -1):
                Pk = points[k] if sk == 1 else ec_neg(points[k], p)
                need = ec_add(R, ec_neg(Pk, p), p)
                for (i, j, si, sj) in pair_table.get(need, ()):
                    if i == k or j == k:
                        repeated += 1
                        continue
                    triple = tuple(sorted((i, j, k)))
                    signs = {i: si, j: sj, k: sk}
                    key = (triple, tuple(signs[t] for t in triple))
                    if key in found:
                        continue
                    found.add(key)
                    signed = [points[t] if signs[t] == 1 else ec_neg(points[t], p)
                              for t in triple]
                    if any(ec_add(signed[u], signed[v], p) is None
                           for u, v in combinations(range(3), 2)):
                        trivial += 1
                        continue
                    verifications += 1
                    total = ec_add(ec_add(signed[0], signed[1], p), signed[2], p)
                    if total != R:
                        failed += 1
                    else:
                        hits += 1
    return hits, verifications, failed, repeated, trivial


def count_bruteforce(points, targets, p):
    """Independent recount: enumerate every signed triple once."""
    sums = {}
    for triple in combinations(range(len(points)), 3):
        for mask in range(8):
            total = None
            for idx, t in enumerate(triple):
                pt = points[t] if (mask >> idx) & 1 else ec_neg(points[t], p)
                total = ec_add(total, pt, p)
            sums[total] = sums.get(total, 0) + 1
    return sum(sums.get(R, 0) for R in targets)


def main():
    per_curve = []
    tot = {"hits_Fx": 0, "hits_Fu": 0, "verifications": 0, "failed": 0,
           "repeated_x_rejected": 0, "trivial": 0}
    for i, (p, b, r) in enumerate(CURVES):
        P, omega, lam = certify_curve(p, b, r)
        fx_xs = build_fx(random.Random(7422001 + 100 * i), b, p)
        fu_xs = build_fu(random.Random(7422002 + 100 * i), b, p, omega)
        assert len(set(fx_xs)) == B and len(set(fu_xs)) == 3 * B
        assert all((x ** 3 + b) % p == (lift(x, b, p)[1] ** 2) % p
                   for x in fx_xs + fu_xs)
        rng_t = random.Random(7422003 + 100 * i)
        cs = set()
        while len(cs) < TARGETS_PER_CURVE:
            cs.add(rng_t.randrange(1, r))
        targets = [ec_mul(c, P, p) for c in sorted(cs)]
        assert len(set(targets)) == TARGETS_PER_CURVE
        row = {"i": i, "p": p, "b": b, "r": r, "bits": p.bit_length(),
               "P": list(P), "omega": omega, "lambda": lam,
               "Fx_x": fx_xs, "Fu_x": fu_xs}
        for name, xs in (("Fx", fx_xs), ("Fu", fu_xs)):
            points = [lift(x, b, p) for x in xs]
            hits, ver, failed, rep, triv = count_mitm(points, targets, p)
            recount = count_bruteforce(points, targets, p)
            assert recount == hits, (name, i, recount, hits)
            row[f"hits_{name}"] = hits
            row[f"recount_{name}"] = recount
            tot[f"hits_{name}"] += hits
            tot["verifications"] += ver
            tot["failed"] += failed
            tot["repeated_x_rejected"] += rep
            tot["trivial"] += triv
        per_curve.append(row)

    ratio = tot["hits_Fu"] / tot["hits_Fx"]
    rel_err = abs(ratio - PREDICTION) / PREDICTION
    inv_r_sum = sum(1.0 / r for _, _, r in CURVES)
    expected_fx = TARGETS_PER_CURVE * 8 * math.comb(B, K) * inv_r_sum
    expected_fu = TARGETS_PER_CURVE * 8 * math.comb(3 * B, K) * inv_r_sum

    rng_boot = random.Random(7422999)
    boot = []
    for _ in range(5000):
        sample = [per_curve[rng_boot.randrange(len(per_curve))]
                  for _ in range(len(per_curve))]
        boot.append(sum(s["hits_Fu"] for s in sample)
                    / sum(s["hits_Fx"] for s in sample))
    boot.sort()
    ci = [boot[int(0.025 * (len(boot) - 1))], boot[int(0.975 * (len(boot) - 1))]]

    if tot["failed"] > 0 or rel_err > 0.20:
        verdict = "refutes"
    elif rel_err <= 0.10:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    result = {
        "ok": tot["failed"] == 0 and tot["trivial"] == 0,
        "task": "T-7422",
        "B": B, "k": K,
        "curves": len(CURVES),
        "targets_per_curve": TARGETS_PER_CURVE,
        "targets_total": TARGETS_PER_CURVE * len(CURVES),
        "hits_Fx": tot["hits_Fx"],
        "hits_Fu": tot["hits_Fu"],
        "ratio": ratio,
        "prediction": PREDICTION,
        "prediction_num": PREDICTION_NUM,
        "prediction_den": PREDICTION_DEN,
        "relative_error": rel_err,
        "expected_Fx_uniform": expected_fx,
        "expected_Fu_uniform": expected_fu,
        "curve_paired_bootstrap_95ci": ci,
        "bootstrap_reps": 5000,
        "verifications": tot["verifications"],
        "failed_hits": tot["failed"],
        "trivial_cancellations": tot["trivial"],
        "repeated_x_candidates_rejected": tot["repeated_x_rejected"],
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
        "per_curve": per_curve,
    }
    print(json.dumps(result, indent=1))
    print("ECDLP_RESULT_JSON " + json.dumps(
        {k: v for k, v in result.items() if k != "per_curve"}, sort_keys=True))


if __name__ == "__main__":
    main()
