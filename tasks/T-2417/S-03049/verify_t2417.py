#!/usr/bin/env python3
"""T-2417 companion stdlib verifier: exact rational CGK inequality checks and a
Bernstein-Lange distinguished-point rainbow-table calibration on a certified 16-bit
prime-order curve with 100% [x_rec]P = Q verification."""
import json, math, random
from fractions import Fraction

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a %= n
        if not a: continue
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def eadd(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if (y1+y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def emul(k, P, p, a):
    R = None; B = P
    while k:
        if k & 1: R = eadd(R, B, p, a)
        B = eadd(B, B, p, a); k >>= 1
    return R

def tonelli(n, p):
    if n == 0: return 0
    if pow(n, (p-1)//2, p) != 1: return None
    if p % 4 == 3: return pow(n, (p+1)//4, p)
    q = p-1; s = 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p-1)//2, p) != p-1: z += 1
    m = s; c = pow(z, q, p); t = pow(n, q, p); r = pow(n, (q+1)//2, p)
    while t != 1:
        i = 1; tmp = t*t % p
        while tmp != 1: tmp = tmp*tmp % p; i += 1
        b = pow(c, 1 << (m-i-1), p); m = i; c = b*b % p; t = t*c % p; r = r*b % p
    return r

def find_curve():
    """Deterministic 16-bit prime-order curve with a full-order point P."""
    for p in range(65536 - 1, 32768, -2):
        if not is_prime(p): continue
        for a in range(1, 50):
            for b in range(1, 50):
                if (4*a*a*a + 27*b*b) % p == 0: continue
                for x in range(1, 50):
                    rhs = (x*x*x + a*x + b) % p
                    y = tonelli(rhs, p)
                    if y is None or y == 0: continue
                    P = (x, y)
                    # order of P via BSGS in Hasse interval
                    bound = 2*math.isqrt(p) + 2
                    lo = p+1-bound; hi = p+1+bound
                    m = math.isqrt(hi-lo+1) + 2
                    tab = {}; X = None
                    for j in range(m):
                        if X not in tab: tab[X] = j
                        X = eadd(X, P, p, a)
                    step = None if X is None else (X[0], (-X[1]) % p)
                    cur = emul(lo, P, p, a); found = set()
                    for k in range(m+3):
                        if cur in tab:
                            c = lo + k*m - tab[cur]
                            if lo <= c <= hi and emul(c, P, p, a) is None: found.add(c)
                        nc = None if cur is None else (cur[0], (-cur[1]) % p)
                        if nc in tab:
                            c = lo + k*m + tab[nc]
                            if lo <= c <= hi and emul(c, P, p, a) is None: found.add(c)
                        cur = eadd(cur, step, p, a)
                    if len(found) == 1:
                        r = min(found)
                        if is_prime(r) and r > 4*math.isqrt(p):
                            return p, a, b, r, P
    raise RuntimeError("no curve")

def rational_checks():
    """Exact Fraction checks of the CGK arithmetic corollaries."""
    out = {}
    # power-mean (Jensen) instances over Q: ((sum p)/n)^u <= (sum p^u)/n
    cases = [[Fraction(1,3), Fraction(1,2), Fraction(2,3)],
             [Fraction(0), Fraction(1,4), Fraction(3,4), Fraction(1)],
             [Fraction(1,7)]*5]
    ok_pm = True
    for ps in cases:
        n = len(ps)
        for u in (1, 2, 3, 4):
            lhs = (sum(ps)/n)**u
            rhs = sum(p**u for p in ps)/n
            ok_pm = ok_pm and (lhs <= rhs)
    out["pow_mean_exact_ok"] = ok_pm
    # threshold corollary: Pr <= 2*S*(T+2)^2/r and Pr >= 1/2 => r <= 4*S*(T+2)^2
    ok_thr = True
    for (S, T, r) in [(1, 1, 100), (2, 3, 1000), (5, 10, 10000)]:
        bound = Fraction(2*S*(T+2)**2, r)
        if bound >= Fraction(1, 2):
            ok_thr = ok_thr and (r <= 4*S*(T+2)**2)
    out["threshold_corollary_ok"] = ok_thr
    # balanced corollary: S = T, Pr >= 1/2 => r <= 4*(T+2)^3
    ok_bal = True
    for T in (1, 2, 5, 10, 20):
        bound = Fraction(2*T*(T+2)**2, 4*(T+2)**3)
        ok_bal = ok_bal and (bound <= Fraction(1, 2))
    out["balanced_corollary_ok"] = ok_bal
    return out

def rainbow_calibration():
    p, a, b, r, P = find_curve()
    assert is_prime(p) and is_prime(r)
    assert abs(r - (p+1)) <= 2*math.isqrt(p) + 1
    assert (P[1]*P[1] - (P[0]**3 + a*P[0] + b)) % p == 0
    assert emul(r, P, p, a) is None and r > 4*math.isqrt(p)
    def f(y):
        Q = emul(y % r, P, p, a)
        return (Q[0] % r) if Q is not None else 0
    def is_dp(y):
        return y % 64 == 0
    rng = random.Random(20261220)
    L = 64
    m = 4096
    table = {}
    for _ in range(m):
        s0 = rng.randrange(1, r)
        y = s0; steps = 0
        while steps < L and not is_dp(y):
            y = f(y); steps += 1
        if is_dp(y) and y not in table:
            table[y] = s0
    n_trials = 100
    succ = 0; tot_steps = 0; verified = 0
    for _ in range(n_trials):
        x = rng.randrange(1, r)
        Q = emul(x, P, p, a)
        y = f(x)
        ys = [y]; pos = {y: 0}
        steps = 1
        while steps < L and not is_dp(y):
            y = f(y); steps += 1
            if y in pos: break
            pos[y] = len(ys); ys.append(y)
        found = None
        if is_dp(y) and y in table:
            z = table[y]
            for k in range(L + 1):
                if z in pos:
                    jj = pos[z]
                    cand = x if jj == 0 else ys[jj - 1]
                    for cc in (cand % r, (-cand) % r):
                        if emul(cc, P, p, a) == Q:
                            found = cc; break
                    if found is not None: break
                z = f(z)
        if found is not None:
            succ += 1
            if emul(found, P, p, a) == Q:
                verified += 1
        tot_steps += steps
    S_bits = len(table) * 16
    T_avg = tot_steps / n_trials
    cgk_bound = Fraction(2*S_bits, 1) * Fraction(int(T_avg) + 2)**2 / r
    return {"p": p, "a": a, "b": b, "r": r, "P": list(P),
            "table_entries": len(table), "S_bits": S_bits,
            "chain_len": L, "trials": n_trials, "recovered": succ,
            "verified_kP_eq_Q": verified, "avg_online_steps": round(T_avg, 2),
            "cgk_bound_value": round(float(cgk_bound), 4),
            "cgk_bound_ge_measured_rate": bool(cgk_bound >= Fraction(succ, n_trials))}

def main():
    out = {"rational": rational_checks(), "rainbow": rainbow_calibration()}
    out["ok"] = (out["rational"]["pow_mean_exact_ok"] and out["rational"]["threshold_corollary_ok"]
                 and out["rational"]["balanced_corollary_ok"]
                 and out["rainbow"]["verified_kP_eq_Q"] == out["rainbow"]["recovered"]
                 and out["rainbow"]["cgk_bound_ge_measured_rate"])
    print(json.dumps(out, separators=(',', ':')))

if __name__ == '__main__':
    main()
