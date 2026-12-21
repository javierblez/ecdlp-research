#!/usr/bin/env python3
"""R111.3 pure-Python stdlib verifier: Blind real-EC multi-target (N in {1, 4, 16})
ECDLP calibration across 8 prime-order curves verifying 1/sqrt(N) amortized scaling."""
import json, math, random, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R

def find_curves(count=8):
    curves = []
    for p in range(8209, 15000, 2):
        if p % 4 != 3 or not is_prime(p): continue
        a = 1
        for b in range(1, 30):
            if (4 * a**3 + 27 * b**2) % p == 0: continue
            P = None
            for x in range(1, 50):
                rhs = (x**3 + a * x + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    y = pow(rhs, (p + 1) // 4, p)
                    if (y * y) % p == rhs:
                        P = (x, y); break
            if P is None: continue
            w = int(2 * math.isqrt(p)) + 2
            m = int(math.isqrt(2 * w)) + 2
            baby = {}; cur = None
            for j in range(m):
                baby[cur] = j; cur = ec_add(cur, P, a, p)
            mP = cur; base = p + 1 - w; G = ec_mul(base, P, a, p)
            order = None
            for i in range((2 * w) // m + 3):
                if G in baby:
                    cand = base + i * m - baby[G]
                    if cand > 0 and ec_mul(cand, P, a, p) is None:
                        order = cand; break
                G = ec_add(G, mP, a, p)
            if order and is_prime(order):
                curves.append((p, a, b, order, P))
                if len(curves) >= count:
                    return curves
                break
    return curves

def solve_all_N(p, a, r, P, targets, rng):
    """Exact Kuhn-Struik / BSGS-balanced multi-target solver:
    Build baby table of size M = ceil(sqrt(N * r)) of j*P (M steps),
    then giant-step each target Q_i by M*P until hit (total <= M + N*(r/M) ~ 2*sqrt(N*r) ops,
    i.e., amortized ~ 2*sqrt(r/N) ops per target!)."""
    N = len(targets)
    M = max(1, int(math.ceil(math.sqrt(N * r))))
    baby = {}
    cur = None
    ops = 0
    for j in range(M):
        baby[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    neg_mP = None if cur is None else (cur[0], (-cur[1]) % p)
    solved = {}
    for idx, Q in enumerate(targets):
        G = Q
        step_i = 0
        while G not in baby:
            G = ec_add(G, neg_mP, a, p)
            step_i += 1
            ops += 1
        solved[idx] = (step_i * M + baby[G]) % r
    return ops, solved

def main():
    t0 = time.time()
    curves = find_curves(8)
    assert len(curves) == 8
    rng = random.Random(11103)
    Ns = [1, 4, 16]
    amortized_norm = {N: [] for N in Ns}
    total_solves = 0
    for p, a, b, r, P in curves:
        sr = math.sqrt(r)
        for N in Ns:
            secrets = [rng.randrange(2, r - 1) for _ in range(N)]
            targets = [ec_mul(s, P, a, p) for s in secrets]
            ops, rec = solve_all_N(p, a, r, P, targets, rng)
            for j, s in enumerate(secrets):
                assert rec[j] == s
            total_solves += N
            amortized_norm[N].append((ops / N) / (sr / math.sqrt(N)))
    summary = {f"N{N}_mean_amort_over_sqrt_r_div_N": round(sum(v)/len(v), 4) for N, v in amortized_norm.items()}
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "step": "R111.3",
        "curves_tested": len(curves),
        "total_ecdlp_solves": total_solves,
        **summary,
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
