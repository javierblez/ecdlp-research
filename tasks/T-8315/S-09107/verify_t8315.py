#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8315:
Galbraith-Ruprai negation-map equivalence-class Kangaroo vs. standard
tame-wild Pollard Kangaroo on interval-ECDLP instances of width W = 2^16.

Curve: E / F_p : y^2 = x^3 + 7 with p = 1000003, exact prime order
r = 999007, basepoint G = (2, 579196) (certified inline via exact Legendre
point count, primality, unreduced [r]G = O and [r-1]G = -G).

For 50 deterministically seeded centered intervals k in [-W/2, W/2):
  * standard tame-wild Kangaroo: interval shifted to [0,W), tame start
    (W/2)G, wild start Q=[k]G, positive power-of-two jumps, alternating
    steps, full point-table collision detection (jump table 2^0..2^10);
  * Galbraith-Ruprai negation-map equivalence-class Gaudry-Schost walk:
    canonical representative min(y, p-y) of {P,-P}, tame/wild class sets
    T={[a,-a]: a in [0,W/2]} and W={[n+a,-(n+a)]: a in [-W/4,W/4]},
    distinguished points probability theta=2^-3, jump table 2^0..2^11,
    fruitless-cycle escape with a distinct jump [1009]G.
Reports exact recovery counts, mean total steps / sqrt(W), standard errors,
percentage reduction, and explicit threshold evaluation.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json
import math

P = 1000003
B = 7
R = 999007
G = (2, 579196)
W = 1 << 16
SQRT_W = math.sqrt(W)
HALF_R = R // 2
TRIALS = 50
STD_JB = 11
GR_JB = 13
GR_THETA_BITS = 3
GR_ESCAPE = 1009
GR_MAX_WALK = 5 * (1 << GR_THETA_BITS)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def exact_point_count():
    total = 1 + P
    exp = (P - 1) // 2
    for x in range(P):
        rhs = (x * x * x + B) % P
        if rhs == 0:
            continue
        total += 1 if pow(rhs, exp, P) == 1 else -1
    return total


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def ec_mul(k, pt):
    return ec_mul_unreduced(k % R, pt)


def canon(pt):
    """Canonical representative (x, min(y, p-y)) of the class {P,-P}."""
    x, y = pt
    if y <= P - y:
        return (pt, 1)
    return (ec_neg(pt), -1)


def det_word(label):
    return hashlib.sha256(label.encode("ascii")).digest()


def run_standard(trial):
    k = int.from_bytes(det_word(f"T-8315:std:{trial}"), "big") % W
    Q = ec_mul(k, G)
    js = [ec_mul(1 << i, G) for i in range(STD_JB)]
    tag = b"S"

    def jidx(pt):
        h = hashlib.sha256(tag + pt[0].to_bytes(4, "big")).digest()
        return int.from_bytes(h[:8], "big") % STD_JB

    t0 = W // 2
    T = ec_mul(t0, G)
    Wpt = Q
    dT = 0
    dW = 0
    seenT = {T: 0}
    seenW = {Wpt: 0}
    steps = 0
    while steps < 10000:
        idx = jidx(T)
        T = ec_add(T, js[idx])
        dT += 1 << idx
        steps += 1
        if T in seenW:
            cand = (t0 + dT - seenW[T]) % R
            if cand < W and ec_mul(cand, G) == Q:
                return True, steps, cand == k
        seenT[T] = dT
        idx = jidx(Wpt)
        Wpt = ec_add(Wpt, js[idx])
        dW += 1 << idx
        steps += 1
        if Wpt in seenT:
            cand = (t0 + seenT[Wpt] - dW) % R
            if cand < W and ec_mul(cand, G) == Q:
                return True, steps, cand == k
        seenW[Wpt] = dW
    return False, steps, False


def run_negation(trial):
    ks = int.from_bytes(det_word(f"T-8315:grk:{trial}"), "big") % W - W // 2
    k = ks % R
    Q = ec_mul(k, G)
    js = [ec_mul(1 << i, G) for i in range(GR_JB)]
    esc_pt = ec_mul(GR_ESCAPE, G)
    tag = b"GR"
    theta_mask = (1 << GR_THETA_BITS) - 1

    def det_idx(typ, idx):
        h = det_word(f"T-8315:gr:{trial}{typ}{idx}")
        return int.from_bytes(h[:8], "big")

    def jidx(C):
        h = hashlib.sha256(tag + C[0].to_bytes(4, "big") + C[1].to_bytes(4, "big")).digest()
        return int.from_bytes(h[:8], "big") % GR_JB

    def is_dist(C):
        h = hashlib.sha256(b"D" + C[0].to_bytes(4, "big") + C[1].to_bytes(4, "big")).digest()
        return (h[0] & theta_mask) == 0

    tame_store = {}
    wild_store = {}
    steps = 0
    walk_id = 0

    def do_walk(is_tame):
        nonlocal steps
        if is_tame:
            a_t = det_idx(b":ta:", walk_id) % (W // 2 + 1)
            P0 = ec_mul(a_t, G)
            C, eta = canon(P0)
            d = (eta * a_t) % R
            e = 0
        else:
            a_w = (det_idx(b":wa:", walk_id) % (W // 2 + 1)) - W // 4
            P0 = ec_add(Q, ec_mul(a_w, G))
            C, eta = canon(P0)
            e = eta
            d = (eta * a_w) % R
        recent = set()
        for _ in range(GR_MAX_WALK):
            recent.add(C)
            idx = jidx(C)
            raw = ec_add(C, js[idx])
            if raw is None:
                return False, False
            C, eta = canon(raw)
            d = (eta * (d + (1 << idx))) % R
            e = eta * e
            steps += 1
            if C in recent:
                raw = ec_add(C, esc_pt)
                if raw is None:
                    return False, False
                C, eta = canon(raw)
                d = (eta * (d + GR_ESCAPE)) % R
                e = eta * e
                steps += 1
                recent.clear()
            if is_dist(C):
                if is_tame:
                    if C in wild_store:
                        e2, d2 = wild_store[C]
                        cand = (e2 * (d - d2)) % R
                        signed = cand if cand <= HALF_R else cand - R
                        if -(W // 2) <= signed < W // 2 and ec_mul(cand, G) == Q:
                            return True, cand == k
                    if C not in tame_store:
                        tame_store[C] = d
                else:
                    if C in tame_store:
                        d2 = tame_store[C]
                        cand = (e * (d2 - d)) % R
                        signed = cand if cand <= HALF_R else cand - R
                        if -(W // 2) <= signed < W // 2 and ec_mul(cand, G) == Q:
                            return True, cand == k
                    if C not in wild_store:
                        wild_store[C] = (e, d)
                return False, False
        return False, False

    while steps < 10000:
        ok, exact = do_walk(True)
        if ok:
            return True, steps, exact
        ok, exact = do_walk(False)
        if ok:
            return True, steps, exact
        walk_id += 1
    return False, steps, False


def mean_se(vals):
    n = len(vals)
    mean = sum(vals) / n
    var = sum((x - mean) ** 2 for x in vals) / (n - 1)
    return mean, math.sqrt(var / n)


def main():
    violations = 0
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    order = exact_point_count()
    g_on = on_curve(G)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    if not (p_prime and r_prime and order == R and g_on and rG_O and rm1G_negG):
        violations += 1

    std_steps = []
    std_ok = 0
    neg_steps = []
    neg_ok = 0
    for trial in range(TRIALS):
        ok, steps, exact = run_standard(trial)
        if ok and exact:
            std_ok += 1
        else:
            violations += 1
        std_steps.append(steps)
        ok, steps, exact = run_negation(trial)
        if ok and exact:
            neg_ok += 1
        else:
            violations += 1
        neg_steps.append(steps)

    std_mean_steps, std_se_steps = mean_se(std_steps)
    neg_mean_steps, neg_se_steps = mean_se(neg_steps)
    std_ratio = std_mean_steps / SQRT_W
    neg_ratio = neg_mean_steps / SQRT_W
    std_se_ratio = std_se_steps / SQRT_W
    neg_se_ratio = neg_se_steps / SQRT_W
    speedup_fraction = (std_mean_steps - neg_mean_steps) / std_mean_steps
    speedup_percent = 100.0 * speedup_fraction
    std_in_range = 1.80 <= std_ratio <= 2.35
    neg_in_range = 1.20 <= neg_ratio <= 1.75
    speedup_ok = speedup_fraction >= 0.15
    supported = (
        std_ok == TRIALS and neg_ok == TRIALS
        and std_in_range and neg_in_range and speedup_ok
    )

    out = {
        "task_id": "T-8315",
        "curve": "y^2=x^3+7 over F_1000003",
        "p": P,
        "r": R,
        "W": W,
        "sqrt_W": round(SQRT_W, 6),
        "trials": TRIALS,
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "exact_legendre_order": order,
        "basepoint_on_curve": g_on,
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "standard_recoveries_ok": std_ok,
        "standard_mean_steps": round(std_mean_steps, 4),
        "standard_mean_steps_over_sqrtW": round(std_ratio, 6),
        "standard_se_steps_over_sqrtW": round(std_se_ratio, 6),
        "standard_threshold_1.80_2.35_ok": std_in_range,
        "negation_recoveries_ok": neg_ok,
        "negation_mean_steps": round(neg_mean_steps, 4),
        "negation_mean_steps_over_sqrtW": round(neg_ratio, 6),
        "negation_se_steps_over_sqrtW": round(neg_se_ratio, 6),
        "negation_threshold_1.20_1.75_ok": neg_in_range,
        "speedup_fraction": round(speedup_fraction, 6),
        "speedup_percent": round(speedup_percent, 4),
        "speedup_ge_15_percent_ok": speedup_ok,
        "hypothesis_supported": supported,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": violations == 0 and supported,
    }
    print("T-8315 standard vs Galbraith-Ruprai negation-map Kangaroo verifier: 50 trials W=2^16.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
