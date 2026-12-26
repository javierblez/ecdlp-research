#!/usr/bin/env python3
"""Canonical-branch x-only pseudo-walk vs true and G6-quotient walks on
E_b: y^2=x^3+b, p mod 9 in {4,7} (so p=1 mod 3, beta^3=1 exists in Fp),
24/28/32 bits. Seeded pure stdlib. Identical starts/jumps across walks.
True: S -> S+J_{h(x(S))}. X-only: state x, next_x=min(x(S+J_i),x(S-J_i))
(sign-invariant branch pair; track either representative).
G6: state min{x,beta*x,beta^2*x}, canonical rep (min-x, min-y) + jump,
re-canonicalized (canonical-rep quotient function, not a homomorphism).
Per walker mu/lambda from first repeated state; pairwise merge stats from
trajectory intersections. N_state scale approx p, p/2, p/6 (Hasse scale).
Prints ECDLP_RESULT_JSON line then {"ok": true}."""
import json, math, random, statistics

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def find_prime(rng, bits, mod9):
    while True:
        cand = rng.getrandbits(bits) | (1 << (bits-1)) | 1
        cand += (mod9 - cand) % 9
        if cand.bit_length() != bits: continue
        if is_prime(cand): return cand

def sqrt_mod(a, p):
    a %= p
    if a == 0: return 0
    if pow(a, (p-1)//2, p) != 1: return None
    if p % 4 == 3: return pow(a, (p+1)//4, p)
    q, s = p-1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p-1)//2, p) != p-1: z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q+1)//2, p)
    while t != 1:
        i, tt = 1, t*t % p
        while tt != 1: tt = tt*tt % p; i += 1
        bb = pow(c, 1 << (m-i-1), p); m = i; c = bb*bb % p; t = t*c % p; r = r*bb % p
    return r

def add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1+y2) % p == 0: return None
    if P == Q:
        if y1 % p == 0: return None
        lam = 3*x1*x1 * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def h32(key, seed):
    z = (key + seed) & ((1 << 64)-1)
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9 & ((1 << 64)-1)
    z = (z ^ (z >> 27)) * 0x94d049bb133111eb & ((1 << 64)-1)
    return (z ^ (z >> 31)) & 31

def rand_point(rng, p, b):
    while True:
        x = rng.randrange(p)
        y = sqrt_mod((pow(x, 3, p) + b) % p, p)
        if y is not None and y != 0:
            return (x, y)

def run_walk(kind, start, jumps, p, beta, seed, cap):
    # returns dict with mu, lambda, steps, escape, trajectory keys
    S = start
    seen = {}
    traj = []
    step = 0
    while True:
        if kind == 'true':
            key = S
        elif kind == 'xonly':
            key = S[0]
        else:  # g6 canonical key; S kept as canonical rep at loop top
            key = S[0]
        if key in seen:
            mu = seen[key]
            return {"mu": mu, "lambda": step-mu, "steps": step,
                    "escape": False, "capped": False, "traj": traj, "cycle": traj[mu:]}
        if step >= cap:
            return {"mu": None, "lambda": None, "steps": step,
                    "escape": False, "capped": True, "traj": traj}
        seen[key] = step
        traj.append(key)
        i = h32(key[0] if kind == 'true' else key, seed)
        J = jumps[i]
        if kind == 'true':
            S = add(S, J, p)
            if S is None:
                return {"mu": None, "lambda": None, "steps": step+1,
                        "escape": True, "capped": False, "traj": traj}
        elif kind == 'xonly':
            A = add(S, J, p)
            B = add(S, (J[0], (-J[1]) % p), p)
            if A is None and B is None:
                return {"mu": None, "lambda": None, "steps": step+1,
                        "escape": True, "capped": False, "traj": traj}
            if B is None or (A is not None and A[0] <= B[0]):
                S = A
            else:
                S = B
        else:
            T = add(S, J, p)
            if T is None:
                return {"mu": None, "lambda": None, "steps": step+1,
                        "escape": True, "capped": False, "traj": traj}
            xs = [T[0], beta*T[0] % p, beta*beta % p * T[0] % p]
            xm = min(xs)
            ym = min(T[1], (-T[1]) % p)
            S = (xm, ym)
        step += 1

def main():
    rows = []
    viol = 0
    for mod9 in (4, 7):
        for bits, nwalk in ((24, 24), (28, 16), (32, 8)):
            seed = 9581000 + mod9*100 + bits
            rng = random.Random(seed)
            p = find_prime(rng, bits, mod9)
            b = rng.randrange(1, 1000)
            beta = None
            for g in range(2, 200):
                cand = pow(g, (p-1)//3, p)
                if cand != 1:
                    beta = cand; break
            assert beta is not None and pow(beta, 3, p) == 1 and p % 9 == mod9
            jumps = [rand_point(rng, p, b) for _ in range(32)]
            starts = [rand_point(rng, p, b) for _ in range(nwalk)]
            for (x, y) in jumps + starts:
                if (y*y - pow(x, 3, p) - b) % p != 0: viol += 1
            cap = int(4*math.sqrt(p)) + 100
            walks = {}
            for kind, nscale in (('true', p), ('xonly', p/2), ('g6', p/6)):
                results = []
                for st in starts:
                    if kind == 'g6':
                        xs = [st[0], beta*st[0] % p, beta*beta % p * st[0] % p]
                        st0 = (min(xs), min(st[1], (-st[1]) % p))
                    else:
                        st0 = st
                    results.append(run_walk(kind, st0, jumps, p, beta, seed, cap))
                done = [r for r in results if r['lambda'] is not None]
                # pairwise merges from trajectory intersections
                pairs = merged = 0
                merge_times = []
                for a in range(len(results)):
                    pos_a = {k: idx for idx, k in enumerate(results[a]['traj'])}
                    for c in range(a+1, len(results)):
                        pairs += 1
                        best = None
                        for idx, k in enumerate(results[c]['traj']):
                            if k in pos_a:
                                t = max(pos_a[k], idx)
                                if best is None or t < best: best = t
                        if best is not None:
                            merged += 1
                            merge_times.append(best)
                sq = math.sqrt(nscale)
                walks[kind] = {
                    "walkers": nwalk, "completed": len(done),
                    "escapes": sum(r['escape'] for r in results),
                    "capped": sum(r['capped'] for r in results),
                    "mean_mu": round(statistics.mean(r['mu'] for r in done), 1) if done else None,
                    "mean_lambda": round(statistics.mean(r['lambda'] for r in done), 1) if done else None,
                    "mean_mu_lambda": round(statistics.mean(r['mu']+r['lambda'] for r in done), 1) if done else None,
                    "norm_mu_lambda": round(statistics.mean(r['mu']+r['lambda'] for r in done)/sq, 3) if done else None,
                    "norm_lambda": round(statistics.mean(r['lambda'] for r in done)/sq, 3) if done else None,
                    "min_lambda": min((r['lambda'] for r in done), default=None),
                    "pairs": pairs, "merged_pairs": merged,
                    "merge_frac": round(merged/pairs, 3) if pairs else None,
                    "mean_merge_time": round(statistics.mean(merge_times), 1) if merge_times else None,
                    "norm_merge_time": round(statistics.mean(merge_times)/sq, 3) if merge_times else None,
                    "frac_lambda2": round(sum(1 for r in done if r['lambda']==2)/len(done),3) if done else None,
                    "cycle_key_mean_frac": (round(statistics.mean(k for r in done for k in r['cycle'])/p,6)
                        if done and kind!='true' else None),
                    "raw": [{"mu": r['mu'], "lambda": r['lambda'],
                             "escape": r['escape'], "capped": r['capped']}
                            for r in results],
                }
            ratio = None
            if walks['true']['norm_mu_lambda'] and walks['xonly']['norm_mu_lambda']:
                ratio = round(walks['xonly']['norm_mu_lambda'] /
                              walks['true']['norm_mu_lambda'], 3)
            rows.append({"p_mod9": mod9, "bits": bits, "seed": seed, "p": p,
                         "b": b, "beta": beta, "cap": cap, "walks": walks,
                         "xonly_vs_true_norm_ratio": ratio,
                         "xonly_comparable": bool(ratio and 0.7 <= ratio <= 1.4)})
    out = {"classes": rows, "violations": viol,
           "comparable_classes": sum(r['xonly_comparable'] for r in rows),
           "total_classes": len(rows)}
    print("ECDLP_RESULT_JSON " + json.dumps(out))
    print(json.dumps({"ok": viol == 0}))

if __name__ == "__main__":
    main()
