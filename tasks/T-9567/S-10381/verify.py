#!/usr/bin/env python3
"""T-9567: VOW parallel distinguished-point Pollard rho over G6 classes.

j=0 curves y^2=x^3+b over F_p, p=2^k-c prime, p=1 mod 3, prime order r.
G6 = <-1, phi>, phi(x,y)=(beta*x,y), beta^3=1, phi(P)=[lambda]P,
lambda^2+lambda+1=0 mod r.  Walk state is the canonical class
representative: min{x,beta*x,beta^2*x} with canonical y-sign; the scalar
pair (a,b) for S=aP+bQ is rescaled by the unit/sign used to canonicalise,
so a class collision gives a1+b1*n = a2+b2*n (mod r) directly.
r-adding walk, 64 partitions, distinguished points (class id with t low
zero bits, theta=2^-t), W walkers interleaved round-robin (simulated
parallelism: total work = sum of walker steps, wall steps = total/W).
Pure stdlib, fixed seeds, deterministic.
"""
import json, math, random, time

INSTANCES = [  # k, p=2^k-c, b, r (prime order, certified in-script)
    (16, 65521, 17, 65353),
    (20, 1048573, 2, 1049791),
    (24, 16777213, 7, 16770451),
]
TRIALS = {16: 32, 20: 20, 24: 12}
THETA_BITS = {16: 4, 20: 5, 24: 6}   # theta = 2^-t
PARTS = 64
TOLERANCE = 0.35

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p

def mul(k, P, p):
    R = None
    while k:
        if k & 1: R = add(R, P, p)
        P = add(P, P, p); k >>= 1
    return R

def setup(p, b, r):
    assert is_prime(p) and is_prime(r) and p % 3 == 1
    # generator: first point found (group order prime => generates)
    P = None
    for x in range(p):
        f = (x * x * x + b) % p
        if f and pow(f, (p - 1) // 2, p) == 1:
            y = pow(f, (p + 1) // 4, p) if p % 4 == 3 else None
            if y is None:
                # Tonelli-Shanks (p=1 mod 4 cases here)
                q, s = p - 1, 0
                while q % 2 == 0: q //= 2; s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1: z += 1
                m, c, t, y = s, pow(z, q, p), pow(f, q, p), pow(f, (q + 1) // 2, p)
                while t != 1:
                    i, tt = 1, t * t % p
                    while tt != 1: tt = tt * tt % p; i += 1
                    bb = pow(c, 1 << (m - i - 1), p)
                    y = y * bb % p; c = bb * bb % p; t = t * c % p; m = i
            P = (x, y); break
    assert P and mul(r, P, p) is None
    # beta: primitive cube root of unity mod p; lambda: phi(P)=[lambda]P
    beta = None
    for g in range(2, 100):
        cand = pow(g, (p - 1) // 3, p)
        if cand != 1: beta = cand; break
    assert beta and pow(beta, 3, p) == 1
    # roots of lam^2+lam+1=0 mod r via Tonelli on discriminant -3
    disc = (-3) % r
    # Tonelli-Shanks for sqrt(-3) mod r
    if r % 4 == 3:
        sq = pow(disc, (r + 1) // 4, r)
    else:
        q, ss = r - 1, 0
        while q % 2 == 0: q //= 2; ss += 1
        z = 2
        while pow(z, (r - 1) // 2, r) != r - 1: z += 1
        m, c, t, sq = ss, pow(z, q, r), pow(disc, q, r), pow(disc, (q + 1) // 2, r)
        while t != 1:
            i, tt = 1, t * t % r
            while tt != 1: tt = tt * tt % r; i += 1
            bb = pow(c, 1 << (m - i - 1), r)
            sq = sq * bb % r; c = bb * bb % r; t = t * c % r; m = i
    assert sq * sq % r == disc
    lam = None
    for root in ((sq - 1) * pow(2, -1, r) % r, (-sq - 1) * pow(2, -1, r) % r):
        if mul(root, P, p) == (beta * P[0] % p, P[1]):
            lam = root; break
    assert lam is not None and (lam * lam + lam + 1) % r == 0
    return P, beta, lam

def canon(S, a, bb, p, r, beta, lam):
    """Canonical G6 representative; returns (point, a', b', class_id)."""
    x, y = S
    xs = (x, beta * x % p, beta * beta % p * x % p)
    units = (1, lam, lam * lam % r)
    i = min(range(3), key=lambda j: xs[j])
    cx, u = xs[i], units[i]
    a, bb = a * u % r, bb * u % r
    cy = y
    if cy > p // 2:
        cy = p - cy; a, bb = (-a) % r, (-bb) % r
    return (cx, cy), a, bb, cx

def solve(p, b, r, P, beta, lam, n, W, tbits, rng):
    Q = mul(n, P, p)
    theta = 2.0 ** -tbits
    mask = (1 << tbits) - 1
    # r-adding jumps J_i = u_i P + v_i Q
    jumps = []
    for _ in range(PARTS):
        u, v = rng.randrange(r), rng.randrange(r)
        J = add(mul(u, P, p), mul(v, Q, p), p)
        jumps.append((J, u, v))
    dps = {}
    total = 0; restarts = 0; trails = 0
    cap = int(25 / theta) + 50
    # walker state: [point, a, b, steps_in_trail] or None to (re)start
    walkers = [None] * W
    while True:
        for wi in range(W):
            if walkers[wi] is None:
                a0, b0 = rng.randrange(r), rng.randrange(r)
                S = add(mul(a0, P, p), mul(b0, Q, p), p)
                if S is None: continue
                S, a0, b0, cid = canon(S, a0, b0, p, r, beta, lam)
                walkers[wi] = [S, a0, b0, 0, set()]; trails += 1
            S, a, bb, steps, seen = walkers[wi]
            cid = S[0]
            # hash-mix class id: min{x,beta x,beta^2 x} is skewed to small
            # values, so raw low bits are biased for DP/partition choice
            h = (cid ^ (cid >> 16)) * 0x45D9F3B & 0xFFFFFFFF
            h = (h ^ (h >> 16)) * 0x45D9F3B & 0xFFFFFFFF
            h ^= h >> 16
            if h & mask == 0:  # distinguished point
                if cid in dps:
                    a2, b2 = dps[cid]
                    den = (bb - b2) % r
                    if den != 0:
                        nn = (a2 - a) * pow(den, -1, r) % r
                        if mul(nn, P, p) == Q:
                            return dict(n_found=nn, total_work=total,
                                        wall_steps=total / W, dps=len(dps),
                                        restarts=restarts, trails=trails)
                    restarts += 1; walkers[wi] = None; continue
                dps[cid] = (a, bb); walkers[wi] = None; continue
            if cid in seen:  # fruitless cycle in this trail
                restarts += 1; walkers[wi] = None; continue
            seen.add(cid)
            J, u, v = jumps[h % PARTS]
            S2 = add(S, J, p); total += 1; steps += 1
            if S2 is None or steps > cap:
                restarts += 1; walkers[wi] = None; continue
            S2, a, bb, _ = canon(S2, (a + u) % r, (bb + v) % r, p, r, beta, lam)
            walkers[wi] = [S2, a, bb, steps, seen]

def main():
    t0 = time.time()
    rows = []; summary = []
    all_ok = True
    for k, p, b, r in INSTANCES:
        P, beta, lam = setup(p, b, r)
        theta = 2.0 ** -THETA_BITS[k]
        for W in (1, 2, 4):
            works = []; cfg_restarts = 0; cfg_trails = 0
            for trial in range(TRIALS[k]):
                rng = random.Random(9567000 + 1000 * k + 100 * W + trial)
                n = rng.randrange(1, r)
                res = solve(p, b, r, P, beta, lam, n, W, THETA_BITS[k], rng)
                ok = res["n_found"] == n
                all_ok = all_ok and ok
                works.append(res["total_work"]); cfg_restarts += res["restarts"]; cfg_trails += res["trails"]
                rows.append(dict(k=k, W=W, trial=trial, work=res["total_work"],
                                 dps=res["dps"], restarts=res["restarts"],
                                 trails=res["trails"], cert_ok=ok))
            mean = sum(works) / len(works)
            model = math.sqrt(math.pi * r / 12) + W / (2 * theta)  # sqrt(pi*M/2), M=r/6 classes
            mem_model = theta * model
            mem_bound = W * theta * math.sqrt(r / 6)
            ratio = mean / model
            within = abs(ratio - 1) <= TOLERANCE
            all_ok = all_ok and within
            summary.append(dict(k=k, p=p, b=b, r=r, W=W, trials=len(works),
                                theta=theta, mean_work=round(mean, 1),
                                model_work=round(model, 1), ratio=round(ratio, 3),
                                within_tolerance=within,
                                mem_model_entries=round(mem_model, 1),
                                mem_Wtheta_sqrt_r6=round(mem_bound, 1), restarts=cfg_restarts, trails=cfg_trails,
                                restart_prob_per_trail=round(cfg_restarts / max(cfg_trails,1), 4),
                                baseline_single_walker=round(math.sqrt(math.pi * r / 12), 1),
                                task_stated_sqrt_pi_r_6=round(math.sqrt(math.pi * r / 6), 1)))
    out = dict(task="T-9567", ok=bool(all_ok), tolerance=TOLERANCE,
               elapsed_s=round(time.time() - t0, 2), summary=summary, trials=rows)
    print("ECDLP_RESULT_JSON: " + json.dumps(out))
    return 0 if all_ok else 1

if __name__ == "__main__":
    raise SystemExit(main())
