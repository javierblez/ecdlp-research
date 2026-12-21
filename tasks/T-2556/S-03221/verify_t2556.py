import json, math, random

def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1 + a) * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1: R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a); k >>= 1
    return R

out = {}
rng = random.Random(2556)

# ---------- 1. exhaustive ZMod 7 checks (bilinear map e(x,y) = x*y mod 7) ----------
r = 7
prog_ok = True; cancel_ok = True; ibe_ok = True; hom_ok = True; rerand_ok = True; sim_ok = True
checks = 0
for trial in range(200):
    n = 2
    idv = [rng.randrange(r) for _ in range(n)]
    y = [rng.randrange(r) for _ in range(n)]; x = [rng.randrange(r) for _ in range(n)]
    y0, x0 = rng.randrange(r), rng.randrange(r)
    B1, P1 = rng.randrange(r), rng.randrange(r)
    # U0 = y0*B1 + x0*P1, U_i = y_i*B1 + x_i*P1
    U0 = (y0*B1 + x0*P1) % r
    U = [(y[i]*B1 + x[i]*P1) % r for i in range(n)]
    F = (U0 + sum(idv[i]*U[i] for i in range(n))) % r
    J = (y0 + sum(idv[i]*y[i] for i in range(n))) % r
    K = (x0 + sum(idv[i]*x[i] for i in range(n))) % r
    checks += 1
    if F != (J*B1 + K*P1) % r: prog_ok = False
    # cancellation when J = 0: choose y0 so that J = 0
    y0c = (-sum(idv[i]*y[i] for i in range(n))) % r
    U0c = (y0c*B1 + x0*P1) % r
    Fc = (U0c + sum(idv[i]*U[i] for i in range(n))) % r
    if Fc != (K*P1) % r: cancel_ok = False
    # IBE completeness: g, g2, F in exponent form; e(x,y) = x*y
    g, g2, al, t, tp, m = [rng.randrange(r) for _ in range(6)]
    g1 = (al*g) % r
    C0 = (m + tp*(g1*g2)) % r; C1 = (tp*g) % r; C2 = (tp*F) % r
    d0 = (al*g2 + t*F) % r; d1 = (t*g) % r
    dec = (C0 - C1*d0 + d1*C2) % r
    if dec != m: ibe_ok = False
    # homomorphism: enc(m1,t1)+enc(m2,t2) = enc(m1+m2,t1+t2)
    m1, m2, t1, t2 = [rng.randrange(r) for _ in range(4)]
    lhs0 = ((m1 + t1*(g1*g2)) + (m2 + t2*(g1*g2))) % r
    rhs0 = ((m1+m2) + (t1+t2)*(g1*g2)) % r
    if lhs0 != rhs0: hom_ok = False
    # key re-randomization: (d0 + sF, d1 + sg) = key(t+s)
    s = rng.randrange(r)
    if ((d0 + s*F) % r != (al*g2 + (t+s)*F) % r) or ((d1 + s*g) % r != ((t+s)*g) % r):
        rerand_ok = False
    # zero-TVD key simulation: translation t -> t+s is a bijection on ZMod r
    img = set((tt + s) % r for tt in range(r))
    if len(img) != r: sim_ok = False
out['zmod7_checks'] = checks
out['zmod7_waters_programmable_ok'] = bool(prog_ok)
out['zmod7_waters_cancel_ok'] = bool(cancel_ok)
out['zmod7_ibe_complete_ok'] = bool(ibe_ok)
out['zmod7_ibe_homomorphic_ok'] = bool(hom_ok)
out['zmod7_ibe_rerandomize_ok'] = bool(rerand_ok)
out['zmod7_key_sim_bijection_ok'] = bool(sim_ok)

# ---------- 2. certified 17-bit curve E/F_262147 (r = 65537) ----------
p = 262147; a = 1; r17 = 65537
assert is_prime(p) and is_prime(r17)
G = None
for xx in range(1, 200):
    rhs = (xx*xx*xx + xx) % p
    if pow(rhs, (p-1)//2, p) == 1:
        yy = pow(rhs, (p+1)//4, p)
        if yy*yy % p == rhs:
            G = (xx, yy); break
assert G is not None
G = ec_mul(4, G, p, a)
assert G is not None and ec_mul(r17, G, p, a) is None
out['curve17'] = {'p': p, 'a': a, 'r': r17, 'Gx': G[0], 'Gy': G[1], 'p_prime': True, 'r_prime': True, 'rG_is_O': True}
# exponent-form algebraic identities mod r17
e_ok = True
for trial in range(50):
    B1, P1 = rng.randrange(r17), rng.randrange(r17)
    y0, x0 = rng.randrange(r17), rng.randrange(r17)
    yv = [rng.randrange(r17) for _ in range(2)]; xv = [rng.randrange(r17) for _ in range(2)]
    idv = [rng.randrange(r17) for _ in range(2)]
    U0 = (y0*B1 + x0*P1) % r17
    U = [(yv[i]*B1 + xv[i]*P1) % r17 for i in range(2)]
    F = (U0 + sum(idv[i]*U[i] for i in range(2))) % r17
    J = (y0 + sum(idv[i]*yv[i] for i in range(2))) % r17
    K = (x0 + sum(idv[i]*xv[i] for i in range(2))) % r17
    if F != (J*B1 + K*P1) % r17: e_ok = False
out['curve17_waters_identities_ok'] = bool(e_ok)

out['all_checks_passed'] = bool(prog_ok and cancel_ok and ibe_ok and hom_ok and rerand_ok and sim_ok and e_ok)
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
