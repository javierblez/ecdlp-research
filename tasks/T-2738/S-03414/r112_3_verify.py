#!/usr/bin/env python3
"""T-2738 (Smart-Lift.3) pure-Python stdlib verifier: Cross-curve Hensel-lift census
contrasting 10 anomalous (#E(F_p)=p) vs 20 non-anomalous prime-order (#E(F_p)=r!=p) curves."""
import json, math, random, time

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def ec_add_mod(P, Q, a, mod):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, mod) % mod
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)

def ec_mul_mod(k, P, a, mod):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add_mod(R, Q, a, mod)
        Q = ec_add_mod(Q, Q, a, mod)
        k >>= 1
    return R

def proj_mul(k, A, a, p2):
    def proj_add(P1, P2):
        X1, Y1, Z1 = P1; X2, Y2, Z2 = P2
        if Z1 % p2 == 0 and X1 % p2 == 0: return P2
        if Z2 % p2 == 0 and X2 % p2 == 0: return P1
        u1 = (Y2 * Z1) % p2; u2 = (Y1 * Z2) % p2
        v1 = (X2 * Z1) % p2; v2 = (X1 * Z2) % p2
        if v1 == v2:
            if u1 != u2: return (0, 1, 0)
            w = (3 * X1 * X1 + a * Z1 * Z1) % p2
            s = (Y1 * Z1) % p2
            B_ = (X1 * Y1 * s) % p2
            h = (w * w - 8 * B_) % p2
            return ((2 * h * s) % p2, (w * (4 * B_ - h) - 8 * Y1 * Y1 * s * s) % p2, (8 * s * s * s) % p2)
        u = (u1 - u2) % p2; v = (v1 - v2) % p2
        v2_ = (v * v) % p2; v3_ = (v2_ * v) % p2; R_ = (v2_ * v2) % p2
        A_ = (u * u * Z1 * Z2 - v3_ - 2 * R_) % p2
        return ((v * A_) % p2, (u * (R_ - A_) - v3_ * u2) % p2, (v3_ * Z1 * Z2) % p2)
    R = (0, 1, 0); cur = A
    while k > 0:
        if k & 1: R = proj_add(R, cur)
        cur = proj_add(cur, cur)
        k >>= 1
    return R

def hensel_lift(P, a, b, p):
    x, y = P; p2 = p * p
    f = (y * y - (x * x * x + a * x + b)) % p2
    t = (-(f // p) * pow(2 * y, -1, p)) % p
    return (x, (y + t * p) % p2)

def main():
    t0 = time.time()
    rng = random.Random(2738)
    anomalous = []
    non_anom = []
    for p in range(101, 2000, 2):
        if not is_prime(p): continue
        for a in range(1, 15):
            for b in range(1, 20):
                if (4 * a**3 + 27 * b**2) % p == 0: continue
                cnt = 1
                for x in range(p):
                    rhs = (x*x*x + a*x + b) % p
                    if rhs == 0: cnt += 1
                    elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
                if cnt == p and len(anomalous) < 10:
                    for x in range(1, p):
                        rhs = (x*x*x + a*x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            for y in range(1, p):
                                if (y * y) % p == rhs:
                                    anomalous.append((p, a, b, cnt, (x, y))); break
                            break
                    break
                elif cnt != p and is_prime(cnt) and len(non_anom) < 20:
                    for x in range(1, p):
                        rhs = (x*x*x + a*x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            for y in range(1, p):
                                if (y * y) % p == rhs:
                                    non_anom.append((p, a, b, cnt, (x, y))); break
                            break
                    break
            if len(anomalous) >= 10 and len(non_anom) >= 20:
                break
        if len(anomalous) >= 10 and len(non_anom) >= 20:
            break
    assert len(anomalous) == 10 and len(non_anom) == 20
    # 1. Verify 100% Smart recovery on 10 anomalous curves (5 secrets each = 50 solves)
    anom_solved = 0
    for p, a, b, r, P in anomalous:
        p2 = p * p
        b_lift = b
        phiP = 0
        for delta in range(5):
            b_cand = b + delta * p
            Pl = hensel_lift(P, a, b_cand, p)
            pP = proj_mul(p, (Pl[0], Pl[1], 1), a, p2)
            assert pP[0] % p == 0 and pP[1] % p != 0
            phiP = (-(pP[0] // p) * pow(pP[1] % p, -1, p)) % p
            if phiP != 0:
                b_lift = b_cand
                break
        assert phiP != 0
        for _ in range(5):
            k = rng.randrange(2, p - 1)
            Q = ec_mul_mod(k, P, a, p)
            Ql = hensel_lift(Q, a, b_lift, p)
            pQ = proj_mul(p, (Ql[0], Ql[1], 1), a, p2)
            phiQ = (-(pQ[0] // p) * pow(pQ[1] % p, -1, p)) % p
            rec = (phiQ * pow(phiP, -1, p)) % p
            assert rec == k
            anom_solved += 1
    # 2. Verify 0% formal-group kernel landing (p*P != O mod p) on 20 non-anomalous curves
    non_anom_kernel_hits = 0
    for p, a, b, r, P in non_anom:
        assert math.gcd(p, r) == 1
        pP_modp = ec_mul_mod(p, P, a, p)
        if pP_modp is None:
            non_anom_kernel_hits += 1
    assert non_anom_kernel_hits == 0
    print("ECDLP_RESULT_JSON=" + json.dumps({
        "task": "T-2738",
        "anomalous_curves": len(anomalous),
        "anomalous_smart_recoveries": anom_solved,
        "non_anomalous_curves": len(non_anom),
        "non_anomalous_kernel_hits": non_anom_kernel_hits,
        "elapsed_sec": round(time.time() - t0, 2),
        "no_sub_sqrt_claim": True,
    }))

if __name__ == "__main__":
    main()
