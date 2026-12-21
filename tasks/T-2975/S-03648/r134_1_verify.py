#!/usr/bin/env python3
import random

# Exact elliptic curve arithmetic modulo M (works over Z/p^2Z via Hensel lift!)
def ec_add_mod(P, Q, a, M):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and y1 == y2:
        num = (3 * x1 * x1 + a) % M
        den = (2 * y1) % M
    else:
        num = (y2 - y1) % M
        den = (x2 - x1) % M
    lam = (num * pow(den, -1, M)) % M
    x3 = (lam * lam - x1 - x2) % M
    y3 = (lam * (x1 - x3) - y1) % M
    return (x3, y3)

def ec_mul_mod(k, P, a, M):
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add_mod(R, A, a, M)
        A = ec_add_mod(A, A, a, M)
        k >>= 1
    return R

def hensel_lift_y(x, y0, a, b, p):
    # Lift y0^2 = x^3 + a*x + b (mod p) to mod p^2
    M = p * p
    f = (y0 * y0 - (x**3 + a * x + b)) % M
    t = ((-f // p) * pow(2 * y0 % p, -1, p)) % p
    y1 = (y0 + t * p) % M
    assert (y1 * y1 - (x**3 + a * x + b)) % M == 0
    return y1

def main():
    # Certified anomalous curve (#E(F_p) = p!): find small anomalous curve directly
    anom = None
    for p in range(101, 600, 2):
        # primality check
        if any(p % d == 0 for d in range(2, int(p**0.5)+1)): continue
        for a in range(1, 12):
            for b in range(1, 12):
                if (4*a**3 + 27*b**2) % p == 0: continue
                n = 1 + sum(1 if (x**3+a*x+b)%p==0 else (2 if pow((x**3+a*x+b)%p,(p-1)//2,p)==1 else 0) for x in range(p))
                if n == p:
                    # find generator
                    for x in range(1, p):
                        rhs = (x**3+a*x+b)%p
                        if pow(rhs,(p-1)//2,p)==1:
                            # sqrt mod p
                            y = next(y for y in range(1, p) if (y*y)%p == rhs)
                            anom = (p, a, b, (x, y)); break
                    break
            if anom: break
        if anom: break
    assert anom is not None
    p, a, b, G = anom
    M = p * p
    # Lift G to E(Z/p^2Z) (using shifted curve b_lift = b + p so G_lift != O in E_1!)
    b_lift = b + p
    Gx, Gy = G[0], hensel_lift_y(G[0], G[1], a, b_lift, p)
    # Compute [p]G_lift in projective coords over Z/p^2Z -> formal group parameter t = -X/Y mod p^2
    # Simpler: compute (p-1)*G_lift and add G_lift using projective formula
    P_pm1 = ec_mul_mod(p - 1, (Gx, Gy), a, M)
    # Verify P_pm1 == -G (mod p), so P_pm1 + G_lift lies in E_1(Z/p^2Z)!
    assert P_pm1[0] % p == Gx % p and (P_pm1[1] + Gy) % p == 0
    # Compute formal-group log psi_p([p]P) = -(x2 - x1) / (y2 - y1) * ... using Smart's exact projective addition:
    # For P1=(x1,y1), P2=(x2,y2) with x1=x2 mod p, y1=-y2 mod p, slope lam = (y2-y1)/(x2-x1) has v_p(den)>=1,
    # so 1/lam = (x2-x1)/(y2-y1) mod p^2 IS -x3/y3 = psi_p(P1 + P2) mod p^2!
    def smart_log(P_fp):
        xl = P_fp[0]
        yl = hensel_lift_y(xl, P_fp[1], a, b_lift, p)
        Q_pm1 = ec_mul_mod(p - 1, (xl, yl), a, M)
        # 1/lam = (xl - Q_pm1[0]) / (yl - Q_pm1[1]) mod p^2 (note yl - Q_pm1[1] = 2*yl != 0 mod p!)
        inv_lam = ((xl - Q_pm1[0]) * pow((yl - Q_pm1[1]) % M, -1, M)) % M
        assert inv_lam % p == 0
        return (inv_lam // p) % p

    lp = smart_log(G)
    assert lp != 0
    inv_lp = pow(lp, -1, p)
    rng = random.Random(20261341)
    solved = 0
    for _ in range(50):
        m = rng.randrange(1, p)
        Q = ec_mul_mod(m, G, a, p)
        lq = smart_log(Q)
        m_rec = (lq * inv_lp) % p
        assert m_rec == m
        solved += 1
    print(f"PASS: R134.1 executed REAL Smart's p-adic attack solving {solved}/50 anomalous ECDLP instances on #E(F_{p})={p} (a={a}, b={b}) in polynomial time")

if __name__ == "__main__":
    main()
