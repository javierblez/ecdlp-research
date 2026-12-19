"""Pollard rho benchmark: plain vs order-6 automorphism classes on j=0 curves.

Method: distinguished-point (DP) collision search with a deterministic
r-adding walk. Plain walk partitions on the point itself; automorphism walk
partitions on the canonical representative of the class
{Z, -Z, phi Z, -phi Z, phi^2 Z, -phi^2 Z} (phi(x,y) = (beta x, y),
phi([lam]P) = [lam] phi(P), lam^2+lam+1 = 0 mod r), so its effective search
space is r/6, giving the predicted sqrt(6) speedup. Distinguished points
restart walks, which handles fruitless cycles and multi-component traps.
"""
import json, math, random, time

def eadd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        if y1 % p == 0: return None
        l = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        d = (x2 - x1) % p
        if d == 0: return None  # defensive: degenerate chord, treated as restart
        l = (y2 - y1) * pow(d, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

def emul(m, P, p):
    R = None; A = P
    while m:
        if m & 1: R = eadd(R, A, p)
        A = eadd(A, A, p); m >>= 1
    return R

def canon(Z, p, beta):
    """canonical representative of the order-6 class; returns (rep, s, k) with
    rep = s * phi^k(Z), s in {1,-1}, k in {0,1,2}; scalars scale by s*lam^k."""
    cands = [(Z[0], Z[1], 1, 0), (Z[0] % p, (p - Z[1]) % p, -1, 0)]
    cur = Z
    for k in (1, 2):
        cur = (beta * cur[0] % p, cur[1])
        cands.append((cur[0], cur[1], 1, k))
        cands.append((cur[0], (p - cur[1]) % p, -1, k))
    bx, by, s, k = min(cands)
    return (bx, by), s, k

def run_dp(P, Q, p, r, use_auto, beta=None, lam=None, seed=7, dp_mod=32, max_ops=None):
    rng = random.Random(seed)
    L = 32
    ms = [rng.randrange(r) for _ in range(L)]
    mpts = [emul(m, P, p) for m in ms]
    table = {}
    ops = 0
    max_ops = max_ops or (8 * math.isqrt(r) + 10 ** 6)
    attempts = 0
    seg = 4 * math.isqrt(r) + 64
    while ops < max_ops:
        attempts += 1
        a, b = rng.randrange(r), rng.randrange(r)
        if use_auto:
            # Fix b's lambda-orbit: start every walk with b = 1; canonicalization
            # keeps b in {+-1, +-lam, +-lam^2}, so all walks share the same slice
            # of classes and can collide. Exact scalars are tracked, so a
            # collision still yields n directly.
            b = 1
        X = eadd(emul(a, P, p), emul(b, Q, p), p)
        if use_auto and X is not None:
            X, s, k = canon(X, p, beta)
            l = (s * pow(lam, k, r)) % r
            a = a * l % r; b = b * l % r   # invariant X == aP + bQ as points
        for _ in range(seg):
            if X is None:
                break  # walked to infinity; restart
            if X[0] % dp_mod == 0:
                if X in table:
                    a1, b1 = table[X]
                    if b1 % r != b % r:
                        n = (a1 - a) * pow((b - b1) % r, -1, r) % r
                        if emul(n, P, p) == Q:
                            return n, ops, attempts
                else:
                    table[X] = (a, b)
            j = hash(X) % L
            Xn = eadd(X, mpts[j], p)
            a = (a + ms[j]) % r
            ops += 1
            if use_auto and Xn is not None:
                Xn, s, k = canon(Xn, p, beta)
                l = (s * pow(lam, k, r)) % r
                a = a * l % r; b = b * l % r
            X = Xn
            if ops >= max_ops:
                break
    return None, ops, attempts

def rho_plain(P, Q, p, r, seed=7):
    n, ops, att = run_dp(P, Q, p, r, False, seed=seed)
    return n, ops

def rho_autom(P, Q, p, r, beta, lam, seed=7):
    n, ops, att = run_dp(P, Q, p, r, True, beta=beta, lam=lam, seed=seed)
    return n, ops

if __name__ == "__main__":
    insts = [i for i in json.load(open("instances.json")) if i.get("verified")]
    out = []
    for inst in insts:
        p, r, b = inst["p"], inst["r"], inst["b"]
        if r.bit_length() > 34: continue
        rng = random.Random(99)
        P = None
        while P is None:
            x = rng.randrange(p); v = (x*x*x + b) % p
            y = pow(v, (p + 1) // 4, p)
            if y*y % p == v: P = (x, y)
        n = rng.randrange(r)
        Q = emul(n, P, p)
        t0 = time.time(); nA, opsA = rho_plain(P, Q, p, r, seed=7); tA = time.time() - t0
        t0 = time.time(); nB, opsB = rho_autom(P, Q, p, r, inst["beta"], inst["lambda"], seed=7); tB = time.time() - t0
        rec = {"k": inst["k"], "r_bits": r.bit_length(),
               "plain_ok": nA == n, "plain_ops": opsA, "plain_s": round(tA, 2),
               "auto_ok": nB == n, "auto_ops": opsB, "auto_s": round(tB, 2),
               "speedup_ops": round(opsA / max(1, opsB), 3), "sqrt6": round(math.sqrt(6), 3)}
        print(json.dumps(rec), flush=True)
        out.append(rec)
    json.dump(out, open("rho_results.json", "w"), indent=1)
    if out:
        print("mean ops speedup:", round(sum(x["speedup_ops"] for x in out) / len(out), 3),
              "(sqrt(6) =", round(math.sqrt(6), 3), ")")
