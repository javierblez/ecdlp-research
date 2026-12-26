#!/usr/bin/env python3
"""Legendre-symbol bias of neighbor product x((k+1)P)x((k-1)P) vs k mod 2,3.
Exact full-group enumeration on four prime-order curves y^2=x^3+x+b over F_p.
Pure stdlib, deterministic. Prints one JSON line."""
import json, math, time

CURVES = [(4001,1,27,4019),(8009,1,77,7919),(12007,1,28,12043),(16001,1,26,15859)]

def is_prime(n):
    if n < 2: return False
    i = 2
    while i*i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def legendre(a,p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a,(p-1)//2,p) == 1 else -1

def add(P,Q,p,a):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2 and (y1+y2) % p == 0: return None
    if P == Q:
        lam = (3*x1*x1+a) * pow(2*y1,-1,p) % p
    else:
        lam = (y2-y1) * pow(x2-x1,-1,p) % p
    x3 = (lam*lam-x1-x2) % p
    return (x3, (lam*(x1-x3)-y1) % p)

def main():
    t0 = time.time(); rows = []; all_ok = True; max_abs_z = 0.0; bound_viol = 0
    for (p,a,b,r) in CURVES:
        assert is_prime(p) and is_prime(r), (p,r)
        assert (4*a**3+27*b*b) % p != 0
        assert abs((p+1)-r) <= 2*math.isqrt(p)+1  # Hasse sanity (non-anomalous: r != p)
        assert r != p
        # exact group order by Legendre counting: #E = p+1+sum_x legendre(x^3+ax+b)
        order = p+1+sum(legendre((x*x*x+a*x+b)%p,p) for x in range(p))
        assert order == r, (p,order,r)
        # generator: smallest x>=1, 0<y<p/2
        P = None
        for x in range(1,p):
            rhs = (x*x*x+a*x+b) % p
            if legendre(rhs,p) == 1:
                y = next(yy for yy in range(1,p//2+1) if yy*yy % p == rhs)
                P = (x,y); break
        assert P is not None
        # enumerate multiples Q_k = kP for k=0..r (Q_0=None, Q_r=None)
        xs = [None]*(r+1); Q = None
        for k in range(1,r):
            Q = add(Q,P,p,a); xs[k] = Q[0]
            assert (Q[1]*Q[1]-(Q[0]**3+a*Q[0]+b)) % p == 0
        assert add(Q,P,p,a) is None  # rP = O, P has order r (r prime, P != O)
        xP = P[0]
        # stats: sums[m][c], counts[m][c]
        sums = {2:[0,0],3:[0,0,0]}; counts = {2:[0,0],3:[0,0,0]}
        tot_sum = 0; tot_n = 0; zero_prod = 0; id_checked = 0; id_fail = 0
        for k in range(2,r-1):  # k=2..r-2 inclusive
            prod = xs[k+1]*xs[k-1] % p
            # identity: prod = ((x_k x_P - a)^2 - 4b(x_k+x_P))/(x_k-x_P)^2
            if xs[k] != xP:
                num = ((xs[k]*xP-a)**2 - 4*b*(xs[k]+xP)) % p
                den = (xs[k]-xP)**2 % p
                id_checked += 1
                if num * pow(den,-1,p) % p != prod: id_fail += 1
            chi = legendre(prod,p)
            if chi == 0:
                zero_prod += 1; continue
            tot_sum += chi; tot_n += 1
            for m in (2,3):
                c = k % m; sums[m][c] += chi; counts[m][c] += 1
        cells = {}
        for m in (2,3):
            bound = 4.0/math.sqrt(r/m)
            for c in range(m):
                N = counts[m][c]; mu = sums[m][c]/N; z = mu*math.sqrt(N)
                ok = abs(mu) <= bound
                if not ok: bound_viol += 1
                max_abs_z = max(max_abs_z, abs(z))
                cells[f"m{m}c{c}"] = {"N":N,"sum":sums[m][c],"mu":round(mu,6),
                                      "z":round(z,4),"bound":round(bound,6),"within":ok}
        mu_all = tot_sum/tot_n
        row = {"p":p,"a":a,"b":b,"r":r,"order_counted":order,"generator":list(P),
               "k_range":[2,r-2],"zero_products_excluded":zero_prod,
               "identity_checked":id_checked,"identity_failures":id_fail,
               "N_total":tot_n,"mu_unconditional":round(mu_all,6),
               "z_unconditional":round(mu_all*math.sqrt(tot_n),4),"cells":cells}
        rows.append(row)
        if id_fail or id_checked < 100: all_ok = False
    print(json.dumps({"ok": bool(all_ok and bound_viol==0),
                      "curves": rows, "bound_violations": bound_viol,
                      "max_abs_z": round(max_abs_z,4),
                      "seconds": round(time.time()-t0,2)}))

if __name__ == "__main__":
    main()
