#!/usr/bin/env python3
"""T-9665: double-on-cycle escape vs random restart, canonical x-only walk, s=8 partitions.

Walk: canonical representative (y<=p/2), min-branch x(S+/-M_i),
i=splitmix64(x) mod 8, table keyed by x. This is the setting where
small s creates scalar-neutral fruitless short cycles. (Pilot control:
the same s=8 index on a full-point always-add walk produced 0 fruitless
repeats in 800 runs at 20 bits - there is no cycle to escape there.)
4 curves y^2=x^3+x, p=4r-1 prime, r prime ~20 bits (P order r).
N=100 instances/curve, paired identical instance/jumps/start across
arms. Index splitmix64(x) mod 8, offsets M_j=[u_j]P+[v_j]Q.
Repeat with b!=b' solves n=(a-a')/(b'-b), certified [n]P=Q.
Fruitless repeat (b=b') triggers escape: restart (fresh start, table
cleared) or double (S:=[2]S, (a,b) doubled, table kept).
Failure: not solved within 20*sqrt(r) steps or 100 escapes.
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


def canon(S,a,b,p,r):
    if S is not None and S[1] > p//2:
        return (S[0],p-S[1]), (-a)%r, (-b)%r
    return S,a,b

def fresh(rng,p,r,P,Q):
    while True:
        a=rng.randrange(r); b=rng.randrange(r)
        S=add(mul(a,P,p),mul(b,Q,p),p)
        if S is not None:
            return canon(S,a,b,p,r)

def run_instance(arm, p, r, P, Q, jumps, seed):
    budget = int(20*math.sqrt(r)); max_esc = 100
    rng = random.Random(seed)
    S,a,b = fresh(rng,p,r,P,Q)
    table = {S[0]:(a,b)}; steps = 0; escapes = 0
    while steps < budget and escapes <= max_esc:
        steps += 1
        x1,y1 = S
        (x2,y2), u, v = jumps[splitmix64(x1) % 8]
        if x1 == x2:
            cands=[(add(S,(x2,y2),p),1),(add(S,(x2,p-y2),p),-1)]
            cands=[c for c in cands if c[0] is not None]
            if not cands:
                escapes += 1; S,a,b = fresh(rng,p,r,P,Q); continue
            Snew,sgn = min(cands,key=lambda c:c[0][0])
        else:
            inv = pow(x2-x1,-1,p)
            lp=(y2-y1)*inv%p; xp=(lp*lp-x1-x2)%p; yp=(lp*(x1-xp)-y1)%p
            lm=(-y2-y1)*inv%p; xm=(lm*lm-x1-x2)%p; ym=(lm*(x1-xm)-y1)%p
            if xp<=xm: Snew,sgn=(xp,yp),1
            else: Snew,sgn=(xm,ym),-1
        a=(a+sgn*u)%r; b=(b+sgn*v)%r
        S,a,b = canon(Snew,a,b,p,r)
        if S[0] in table:
            a0,b0 = table[S[0]]
            if (b0-b)%r != 0:
                n=(a-a0)*pow(b0-b,-1,r)%r
                return {"solved":True,"n":n,"steps":steps,"escapes":escapes}
            escapes += 1
            if arm=="restart":
                S,a,b = fresh(rng,p,r,P,Q); table={S[0]:(a,b)}
            elif arm=="restart_keep":
                S,a,b = fresh(rng,p,r,P,Q)
                if S[0] in table:
                    a0,b0=table[S[0]]
                    if (b0-b)%r != 0:
                        n=(a-a0)*pow(b0-b,-1,r)%r
                        return {"solved":True,"n":n,"steps":steps,
                                "escapes":escapes}
                else:
                    table[S[0]]=(a,b)
            else:
                S2=add(S,S,p); a=(2*a)%r; b=(2*b)%r
                if S2 is None:
                    S,a,b = fresh(rng,p,r,P,Q)
                else:
                    S,a,b = canon(S2,a,b,p,r)
                if S[0] in table:
                    a0,b0=table[S[0]]
                    if (b0-b)%r != 0:
                        n=(a-a0)*pow(b0-b,-1,r)%r
                        return {"solved":True,"n":n,"steps":steps,
                                "escapes":escapes}
                else:
                    table[S[0]]=(a,b)
            continue
        table[S[0]]=(a,b)
    return {"solved":False,"n":None,"steps":steps,"escapes":escapes}

def main():
    t0 = time.time(); violations = 0; certs = 0
    curves_out = []
    pooled = {arm: {"solved":0,"fail":0,"steps":0,"escapes":0}
              for arm in ("restart","double","restart_keep")}
    for ci in range(4):
        p, r = find_curve(20, seed=966500+ci*131)
        P = find_P(p, r)
        per = {arm: {"solved":0,"fail":0,"steps":0,"escapes":0,
                     "fail_steps":[]} for arm in ("restart","double","restart_keep")}
        for inst in range(100):
            rng = random.Random(500000+ci*10000+inst)
            n_secret = rng.randrange(1, r); Q = mul(n_secret,P,p)
            jumps = []
            for _ in range(8):
                u = rng.randrange(r); v = rng.randrange(r)
                Jp = add(mul(u,P,p), mul(v,Q,p), p)
                while Jp is None:
                    u = rng.randrange(r); v = rng.randrange(r)
                    Jp = add(mul(u,P,p), mul(v,Q,p), p)
                jumps.append((Jp,u,v))
            for arm in ("restart","double","restart_keep"):
                res = run_instance(arm, p, r, P, Q, jumps,
                                   seed=900000+ci*10000+inst)
                if res["solved"]:
                    certs += 1
                    if mul(res["n"],P,p) != Q or res["n"] != n_secret:
                        violations += 1
                    per[arm]["solved"] += 1
                else:
                    per[arm]["fail"] += 1
                    per[arm]["fail_steps"].append(res["steps"])
                per[arm]["steps"] += res["steps"]
                per[arm]["escapes"] += res["escapes"]
        for arm in pooled:
            for k in ("solved","fail","steps","escapes"):
                pooled[arm][k] += per[arm][k]
            per[arm]["failure_rate"] = per[arm]["fail"]/100
            per[arm]["mean_steps"] = round(per[arm]["steps"]/100,1)
            per[arm]["mean_escapes"] = round(per[arm]["escapes"]/100,2)
        curves_out.append({"curve":ci,"p":p,"r":r,"arms":per})
    for arm in pooled:
        pooled[arm]["failure_rate"] = pooled[arm]["fail"]/400
        pooled[arm]["mean_steps"] = round(pooled[arm]["steps"]/400,1)
        pooled[arm]["mean_escapes"] = round(pooled[arm]["escapes"]/400,2)
    result = {"task":"T-9665","s":8,"N_per_curve":100,"curves":curves_out,
              "pooled":pooled,"certificates":certs,
              "violations":violations,"wall_s":round(time.time()-t0,2)}
    print("ECDLP_RESULT_JSON " + json.dumps(result))
    print(json.dumps({"ok": violations == 0}))

if __name__ == "__main__":
    main()
