#!/usr/bin/env python3
"""T-9658: collision-safe x-only ECDLP walk protocol + benchmark.

Protocol (canonical-representative quotient walk):
  state stored/indexed by x only; representative is the point with
  y <= p//2 (canonical sign). Jump index i = splitmix64(x) mod J
  (J = 4096 main). Branch: next x = min(x(S+J_i), x(S-J_i)); the
  coefficient pair (a,b), S = [a]P + [b]Q, is updated by +/- (u_i,v_i)
  and negated if canonicalisation flips the sign. Anti-backtrack escape:
  if the min candidate equals the previous state's x (the fruitless
  period-2 trap that occurs when the same jump index is drawn at two
  consecutive states), take the max candidate instead; the walker
  carries prev_x in a register, the table still stores x only.
  An x-collision is an
  exact canonical-point collision, giving n = (a-a')/(b'-b) mod r,
  certified by [n]P == Q. Fruitless repeats (b == b') trigger a restart
  with a fresh start; restarts are counted.

Curves: E: y^2 = x^3 + x over F_p, p = 4r-1 prime, r prime.
p = 3 (mod 4) gives #E(F_p) = p+1 = 4r for this curve family
(checked by brute force at p=19 below); P = [4]R has order r.
Baselines on identical curve/P/Q/jump table/starts:
  standard-rho: index x mod 32, full-point table;
  true-walk:    splitmix64 index mod 4096, full-point table, no
                canonicalisation, always S + J_i;
  x-only:       protocol above.
Pure stdlib, deterministic seeds.
"""
import json, math, random, time

MASK64 = (1 << 64) - 1

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):  # det. < 2^64
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else:
            return False
    return True

def find_curve(bits, seed):
    rng = random.Random(seed)
    r = rng.randrange(1 << (bits-1), 1 << bits) | 1
    while True:
        if is_prime(r) and is_prime(4*r - 1):
            return 4*r - 1, r
        r += 2
        if r >= (1 << bits): r = (1 << (bits-1)) + 1

# --- affine arithmetic (a=1, b=0) ---
def add(Pt, Qt, p):
    if Pt is None: return Qt
    if Qt is None: return Pt
    x1,y1 = Pt; x2,y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + 1) * pow(2*y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def mul(k, Pt, p):
    # Jacobian coordinates, a=1; one inversion at the end.
    if k % 1 == 0 and Pt is None: return None
    X,Y,Z = Pt[0], Pt[1], 1
    RX,RY,RZ = 0,1,0
    while k:
        if k & 1:
            RX,RY,RZ = jadd(RX,RY,RZ,X,Y,Z,p)
        X,Y,Z = jdbl(X,Y,Z,p)
        k >>= 1
    if RZ == 0: return None
    zi = pow(RZ, -1, p); zi2 = zi*zi % p
    return (RX*zi2 % p, RY*zi2 % p * zi % p)

def jdbl(X,Y,Z,p):
    if Z == 0 or Y == 0: return (0,1,0)
    XX = X*X % p; YY = Y*Y % p; YYYY = YY*YY % p; ZZ = Z*Z % p
    S = 2*((X+YY)**2 - XX - YYYY) % p
    M = (3*XX + ZZ*ZZ) % p            # a=1: 3X^2 + a Z^4
    T = (M*M - 2*S) % p
    return (T, (M*(S-T) - 8*YYYY) % p, ((Y+Z)**2 - YY - ZZ) % p)

def jadd(X1,Y1,Z1,X2,Y2,Z2,p):
    if Z1 == 0: return (X2,Y2,Z2)
    if Z2 == 0: return (X1,Y1,Z1)
    Z1Z1 = Z1*Z1 % p; Z2Z2 = Z2*Z2 % p
    U1 = X1*Z2Z2 % p; U2 = X2*Z1Z1 % p
    S1 = Y1*Z2 % p * Z2Z2 % p; S2 = Y2*Z1 % p * Z1Z1 % p
    if U1 == U2:
        if S1 != S2: return (0,1,0)
        return jdbl(X1,Y1,Z1,p)
    H = (U2-U1) % p; I = (2*H)**2 % p; J = H*I % p
    rr = 2*(S2-S1) % p; V = U1*I % p
    X3 = (rr*rr - J - 2*V) % p
    Y3 = (rr*(V-X3) - 2*S1*J) % p
    Z3 = (((Z1+Z2)**2 - Z1Z1 - Z2Z2) % p) * H % p
    return (X3,Y3,Z3)

def splitmix64(x):
    z = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return z ^ (z >> 31)

def find_P(p, r):
    for x in range(2, 10000):
        rhs = (x*x*x + x) % p
        y = pow(rhs, (p+1)//4, p)          # p = 3 mod 4
        if y*y % p == rhs:
            P = mul(4, (x,y), p)
            if P is not None and mul(r, P, p) is None:
                return P
    raise RuntimeError("no P")

def run_walk(method, J, p, r, P, Q, jumps, start_seed, max_attempts=25, escape=True):
    """Single-walker full-table collision search. Returns dict."""
    cap = int(8 * math.sqrt(r)) + 100
    total_steps = 0; inversions = 0; cand_adds = 0; escapes = 0; last_entries = 0
    for attempt in range(max_attempts):
        rng = random.Random(start_seed + 1000003*attempt)
        a = rng.randrange(r); b = rng.randrange(r)
        S = add(mul(a,P,p), mul(b,Q,p), p)
        if S is None: continue
        if method == "xonly" and S[1] > p//2:
            S = (S[0], p - S[1]); a, b = (-a) % r, (-b) % r
        table = {}
        key = S[0] if method == "xonly" else S
        table[key] = (a,b)
        steps = 0; prev_x = None
        while steps < cap:
            steps += 1
            x1,y1 = S
            if method == "standard":
                i = x1 % J
            else:
                i = splitmix64(x1) % J
            (x2,y2), u, v = jumps[i]
            if method == "xonly":
                cand_adds += 2
                if x1 == x2:
                    Sp = add(S,(x2,y2),p); Sm = add(S,(x2,p-y2),p)
                    inversions += 2
                    cands = [(Sp,1),(Sm,-1)]
                    cands = [c for c in cands if c[0] is not None]
                    if not cands: break
                    Snew, sgn = min(cands, key=lambda c: c[0][0])
                else:
                    inv = pow(x2-x1, -1, p); inversions += 1
                    lp = (y2-y1)*inv % p; xp = (lp*lp-x1-x2) % p
                    yp = (lp*(x1-xp)-y1) % p
                    lm = (-y2-y1)*inv % p; xm = (lm*lm-x1-x2) % p
                    ym = (lm*(x1-xm)-y1) % p
                    if xp <= xm: Snew, sgn, alt, altsgn = (xp,yp), 1, (xm,ym), -1
                    else:        Snew, sgn, alt, altsgn = (xm,ym), -1, (xp,yp), 1
                    if escape and prev_x is not None and Snew[0] == prev_x \
                            and alt[0] != prev_x:
                        Snew, sgn = alt, altsgn; escapes += 1
                a = (a + sgn*u) % r; b = (b + sgn*v) % r
                if Snew[1] > p//2:
                    Snew = (Snew[0], p-Snew[1]); a, b = (-a) % r, (-b) % r
                prev_x = x1; S = Snew; key = S[0]
            else:
                cand_adds += 1
                if x1 == x2:
                    S = add(S,(x2,y2),p); inversions += 1
                    if S is None: break
                else:
                    lam = (y2-y1) * pow(x2-x1, -1, p) % p; inversions += 1
                    x3 = (lam*lam-x1-x2) % p
                    S = (x3, (lam*(x1-x3)-y1) % p)
                a = (a+u) % r; b = (b+v) % r
                key = S
            if key in table:
                a0,b0 = table[key]
                if (b0-b) % r == 0:
                    break                      # fruitless repeat: restart
                n = (a-a0) * pow(b0-b, -1, r) % r
                total_steps += steps
                return {"solved": True, "n": n, "steps": total_steps,
                        "attempts": attempt+1, "restarts": attempt,
                        "entries": len(table), "inversions": inversions,
                        "cand_adds": cand_adds, "escapes": escapes}
            table[key] = (a,b)
        total_steps += steps; last_entries = len(table)
    return {"solved": False, "n": None, "steps": total_steps,
            "attempts": max_attempts, "restarts": max_attempts,
            "entries": last_entries, "inversions": inversions, "cand_adds": cand_adds, "escapes": escapes}

def main():
    t0 = time.time()
    # sanity: #E(F_19) for y^2=x^3+x is 20 = p+1 (p=19=4*5-1)
    cnt = 1 + sum(1 for x in range(19) for y in range(19)
                  if (y*y - x*x*x - x) % 19 == 0)
    assert cnt == 20, cnt
    violations = 0; certs = 0
    sizes = [(20,6),(28,4),(32,3),(40,1)]
    out_sizes = []
    sweep = []
    for bits, reps in sizes:
        p, r = find_curve(bits, seed=965800+bits)
        P = find_P(p, r)
        rng = random.Random(424242+bits)
        n_secret = rng.randrange(1, r)
        Q = mul(n_secret, P, p)
        assert mul(r,P,p) is None and Q is not None
        # jump table, J=4096, coefficients uniform mod r (Jacobian mul)
        jrng = random.Random(777000+bits)
        jumps = []
        for _ in range(4096):
            u = jrng.randrange(r); v = jrng.randrange(r)
            Jp = add(mul(u,P,p), mul(v,Q,p), p)
            while Jp is None:
                u = jrng.randrange(r); v = jrng.randrange(r)
                Jp = add(mul(u,P,p), mul(v,Q,p), p)
            jumps.append((Jp,u,v))
        fb = (p.bit_length()+7)//8; rb = (r.bit_length()+7)//8
        methods = [("standard",32),("true",4096),("xonly",4096)]
        mres = {}
        for method, J in methods:
            runs = []
            tm = time.time()
            for rep in range(reps):
                res = run_walk(method, J, p, r, P, Q, jumps,
                               start_seed=1000*bits+rep)
                if res["solved"]:
                    certs += 1
                    if mul(res["n"],P,p) != Q or res["n"] != n_secret:
                        violations += 1
                else:
                    violations += 1
                runs.append(res)
            wall = time.time()-tm
            steps = [x["steps"] for x in runs]
            entry_bytes = (fb if method=="xonly" else 2*fb) + 2*rb
            mres[method] = {
                "J": J, "reps": reps, "steps": steps,
                "mean_steps": round(sum(steps)/len(steps),1),
                "mean_steps_over_sqrt_r": round(
                    sum(steps)/len(steps)/math.sqrt(r),4),
                "restarts": sum(x["restarts"] for x in runs),
                "escapes": sum(x["escapes"] for x in runs),
                "mean_entries": round(sum(x["entries"] for x in runs)/len(steps),1),
                "entry_bytes_model": entry_bytes,
                "mean_table_bytes_model": round(
                    sum(x["entries"] for x in runs)/len(steps)*entry_bytes),
                "jump_table_bytes_model": J*(2*fb+2*rb),
                "inversions_per_step": round(
                    sum(x["inversions"] for x in runs)/sum(steps),4),
                "cand_adds_per_step": round(
                    sum(x["cand_adds"] for x in runs)/sum(steps),4),
                "wall_s": round(wall,2)}
        out_sizes.append({"r_bits": bits, "p": p, "r": r,
                          "methods": mres})
        if bits == 28:
            for J, esc in ((32,True),(256,True),(1024,True),(4096,False)):
                runs = []
                for rep in range(reps):
                    res = run_walk("xonly", J, p, r, P, Q, jumps,
                                   start_seed=1000*bits+rep, escape=esc,
                                   max_attempts=6 if J==32 else 25)
                    if res["solved"]:
                        certs += 1
                        if mul(res["n"],P,p) != Q or res["n"] != n_secret:
                            violations += 1
                    runs.append(res)
                steps = [x["steps"] for x in runs]
                sweep.append({"J": J, "escape": esc, "reps": reps, "max_attempts": 6 if J==32 else 25,
                              "solved": sum(1 for x in runs if x["solved"]),
                              "steps": steps,
                              "mean_steps": round(sum(steps)/len(steps),1),
                              "mean_steps_over_sqrt_r": round(
                                  sum(steps)/len(steps)/math.sqrt(r),4),
                              "restarts": sum(x["restarts"] for x in runs),
                              "escapes": sum(x["escapes"] for x in runs)})
    result = {"task":"T-9658","violations":violations,"certificates":certs,
              "sizes":out_sizes,"xonly_J_sweep_28b":sweep,
              "wall_s":round(time.time()-t0,2)}
    print("ECDLP_RESULT_JSON " + json.dumps(result))
    print(json.dumps({"ok": violations == 0}))

if __name__ == "__main__":
    main()
