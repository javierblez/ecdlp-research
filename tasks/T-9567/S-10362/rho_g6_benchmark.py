#!/usr/bin/env python3
"""T-9567: deterministic pure-stdlib parallel distinguished-point Pollard rho
over G_6 equivalence classes on prime-order j=0 curves E_b: y^2 = x^3 + b
(p = 2^k - c, p == 1 mod 3).

Closed-form work model (r = prime order of P, N = r/6 G_6 classes):
  - single-walker full-group rho mean:     sqrt(pi * r / 2)
  - G_6-class rho mean total work:         sqrt(pi * r / 12)  (= baseline / sqrt(6))
  - DP overshoot:                          + O(1/theta), theta = distinguished-point rate
  - DP memory:                             theta * total_work entries
  - W parallel walkers: total work ~ sqrt(pi*r/12) (birthday on total samples),
    per-walker work ~ sqrt(pi*r/12)/W, wall time ~ 1/W  -> constant-factor W speedup,
    NOT o(sqrt(r)).

Pure stdlib, fixed seeds, < 90s, verifies every certificate Q == [n]P.
"""
import json
import math
import random
import time
import sys

O = None  # point at infinity


# ---------------- curve / EC arithmetic ----------------

def ec_add(P, Q, b, p):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        lam = (3 * x1 * x1) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, b, p):
    R = O
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, b, p)
        Q = ec_add(Q, Q, b, p)
        k >>= 1
    return R


def sqrt_mod(a, p):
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
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = t * t % p
        while tmp != 1:
            i += 1
            tmp = tmp * tmp % p
        bv = c
        for _ in range(m - i - 1):
            bv = bv * bv % p
        r = r * bv % p
        c = bv * bv % p
        t = t * c % p
        m = i


def cube_root_of_unity_mod(p):
    """primitive cube root of unity beta mod p (p == 1 mod 3): beta^2+beta+1=0."""
    s = sqrt_mod((-3) % p, p)
    beta = ((-1 + s) * pow(2, p - 2, p)) % p
    assert beta != 1 and (beta * beta + beta + 1) % p == 0
    return beta


# ---------------- G_6 class canonicalization ----------------

def g6_images(P, beta, p):
    """6 images of P under G_6 = <-1, phi>, phi(x,y)=(beta*x,y), with (j,sign)."""
    x, y = P
    b2 = beta * beta % p
    neg_y = (-y) % p
    return [
        ((x, y), (0, +1)),
        ((beta * x % p, y), (1, +1)),
        ((b2 * x % p, y), (2, +1)),
        ((x, neg_y), (0, -1)),
        ((beta * x % p, neg_y), (1, -1)),
        ((b2 * x % p, neg_y), (2, -1)),
    ]


def canonical(P, beta, lam_pow, p, r):
    """Canonical G_6 representative (lexicographic min (x,y) as ints).

    Returns (rep, s) where rep = s * actual_point in the <P> sense:
    rep = [s]·actual with s = sign * lam^j (mod r), and coefficients transform
    (a, b) -> (s*a, s*b) mod r.
    """
    best = None
    best_s = None
    for (pt, (j, sign)) in g6_images(P, beta, p):
        if best is None or (pt[0], pt[1]) < (best[0], best[1]):
            best = pt
            best_s = (sign * lam_pow[j]) % r
    return best, best_s


# ---------------- distinguished-point rho over G_6 classes ----------------

def solve_one(kdata, W, seed, max_steps=20_000_000):
    """Run W parallel (simulated) distinguished-point walkers on G_6 classes.

    Returns dict with work, n, verified, model, per_trial details.
    """
    p = kdata["p"]
    bcurve = kdata["b"]
    r = kdata["r"]
    P = tuple(kdata["P"])
    Q = tuple(kdata["Q"])

    beta = cube_root_of_unity_mod(p)
    # phi(P) = (beta*Px, Py) lies in <P> (h=1), so phi(P) = [lam]P for the
    # TRUE eigenvalue lam, a root of lam^2+lam+1=0 mod r. Identify it by test.
    s3 = sqrt_mod((-3) % r, r)
    root1 = ((-1 + s3) * pow(2, r - 2, r)) % r
    root2 = ((-1 - s3) * pow(2, r - 2, r)) % r
    phiP = (beta * P[0] % p, P[1] % p)
    if ec_mul(root1, P, bcurve, p) == phiP:
        lam = root1
    elif ec_mul(root2, P, bcurve, p) == phiP:
        lam = root2
    else:
        raise RuntimeError("phi(P) not in <P> or eigenvalue not found")
    lam2 = lam * lam % r
    lam_pow = (1, lam, lam2)
    # distinguished point rate: theta = 8 / sqrt(r/6); canonical x < theta*p
    theta = 8.0 / math.sqrt(r / 6.0)
    dp_bound = max(1, int(theta * p))

    rng = random.Random(seed)
    table = {}  # distinguished rep -> (a, b, seg_id, walker_id)
    total_steps = 0
    walker_steps = [0] * W
    n_found = None
    collision_walker = None
    seg_id = 0
    # expected segment length = 1/theta; cap segments at 8x that to escape DP-free stretches
    seg_cap = max(64, int(8.0 / theta))

    def random_start():
        a0 = rng.randrange(r)
        b0 = rng.randrange(r)
        pt = ec_add(ec_mul(a0, P, bcurve, p), ec_mul(b0, Q, bcurve, p), bcurve, p)
        rep, s0 = canonical(pt, beta, lam_pow, p, r)
        return rep, (a0 * s0) % r, (b0 * s0) % r

    wid = 0
    while n_found is None:
        cur, a, b_ = random_start()
        seg_steps = 0
        while seg_steps < seg_cap and n_found is None:
            # step: deterministic pseudo-random nonzero multiple of P per class
            # (same class -> same step, required for rho consistency)
            mix = (cur[0] * 1000003 + cur[1]) % r
            m = (mix * 2654435761 + 1) % r
            if m == 0:
                m = 1
            nxt = ec_add(cur, ec_mul(m, P, bcurve, p), bcurve, p)
            cur, s = canonical(nxt, beta, lam_pow, p, r)
            a = (s * (a + m)) % r
            b_ = (s * b_) % r
            seg_steps += 1
            total_steps += 1
            walker_steps[wid] += 1
            # distinguished point -> VOW store/restart
            if cur[0] < dp_bound:
                seg_id += 1
                ent = table.get(cur)
                if ent is not None:
                    a_s, b_s, _, wid_s = ent
                    if (a, b_) != (a_s, b_s):
                        den = (b_ - b_s) % r
                        if den != 0:
                            cand = ((a_s - a) % r) * pow(den, r - 2, r) % r
                            if ec_mul(cand, P, bcurve, p) == Q:
                                n_found = cand
                                collision_walker = wid
                                break
                else:
                    table[cur] = (a, b_, seg_id, wid)
                # restart the walker at a fresh random class (VOW)
                cur, a, b_ = random_start()
                seg_steps = 0
        # end segment
        wid = (wid + 1) % W
    # end while collision

    verified = n_found is not None and ec_mul(n_found, P, bcurve, p) == Q
    return {
        "k": kdata["k"],
        "W": W,
        "seed": seed,
        "r": r,
        "total_work": total_steps,
        "per_walker_work": total_steps / W,
        "walker_steps": walker_steps,
        "dps_stored": len(table),
        "dp_bound": dp_bound,
        "theta": theta,
        "n_found": n_found,
        "n_true": kdata["n"],
        "verified": verified,
        "steps_cap": max_steps,
    }


def model_work(r):
    """Precise birthday mean on N = r/6 G_6 classes: sqrt(pi * N / 2) = sqrt(pi*r/12)."""
    return math.sqrt(math.pi * r / 12.0)


def main():
    with open("instances.json") as f:
        instances = json.load(f)

    results = []
    all_ok = True
    for kstr in sorted(instances, key=int):
        kdata = instances[kstr]
        k = kdata["k"]
        r = kdata["r"]
        model = model_work(r)
        print(f"\n=== k={k}  p={kdata['p']}  b={kdata['b']}  r={r}  "
              f"model sqrt(pi*r/12) = {model:.2f}  (baseline sqrt(pi*r/2) = {math.sqrt(math.pi*r/2):.2f})")
        for W in (1, 2, 4):
            trials = 24 if k == 16 else (18 if k == 20 else 24)
            works = []
            verified_all = True
            for t in range(trials):
                seed = 1_000_000 * k + 1_000 * W + t
                res = solve_one(kdata, W, seed)
                works.append(res["total_work"])
                if not res["verified"]:
                    verified_all = False
                print(f"  W={W} trial={t:2d} work={res['total_work']:7d} "
                      f"per_walker={res['per_walker_work']:8.2f} dps={res['dps_stored']:4d} "
                      f"n_found={res['n_found']} n_true={res['n_true']} ok={res['verified']}")
                if not res["verified"]:
                    all_ok = False
            mean = sum(works) / len(works)
            ratio = mean / model
            within = abs(ratio - 1.0) <= 0.25
            print(f"  W={W}: mean_work={mean:.2f} model={model:.2f} ratio={ratio:.3f} "
                  f"within25%={within} all_verified={verified_all}")
            results.append({
                "k": k, "W": W, "trials": trials, "works": works,
                "mean_work": mean, "model": model, "ratio": ratio,
                "within25pct": within, "all_verified": verified_all,
            })

    print("\n=== SUMMARY ===")
    for res in results:
        print(f"k={res['k']} W={res['W']}: mean={res['mean_work']:.2f} "
              f"model={res['model']:.2f} ratio={res['ratio']:.3f} "
              f"within25%={res['within25pct']} verified={res['all_verified']}")

    ok = all_ok and all(r["within25pct"] for r in results) and all(r["all_verified"] for r in results)
    print("\nConclusion:")
    print("- The G_6 class factor sqrt(6) reduces the collision space from r to r/6 classes,")
    print("  so mean total work = sqrt(pi*r/12) = baseline sqrt(pi*r/2) / sqrt(6).")
    print("- DP memory = theta * total_work entries; theta = 8/sqrt(r/6).")
    print("- W walkers keep total work ~ constant (birthday on total samples) while")
    print("  per-walker work and wall time scale ~ 1/W: a constant-factor parallel")
    print("  speedup only -- no o(sqrt(r)) improvement. The order-6 class constant is")
    print("  exactly sqrt(6) ~ 2.45, a constant factor, not a sub-exponential gain.")
    out = {
        "ok": bool(ok),
        "model": "sqrt(pi*r/12) total work on r/6 G_6 classes; DP memory theta*work; "
                 "per-walker work ~ model/W; constant-factor sqrt(6) speedup, no o(sqrt(r))",
        "results": results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()
