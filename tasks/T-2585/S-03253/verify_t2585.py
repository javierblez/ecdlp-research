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
rng = random.Random(2585)

# BN254
p_bn = 21888242871839275222246405745257275088696311157297823662689037894645226208583
r_bn = 21888242871839275222246405745257275088548364400416034343698204186575808495617
# BLS12-381
p_381 = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
r_381 = 52435875175126190479447740508185965837690552500527637822603658699938581184513
# BLS12-377
p_377 = 258664426012969094010652733694893533536393512754914660539884262666720468348340822774968888139573360124440321458177
r_377 = 8444461749428370424248824938781546531375899335154063827935233455917409239041

u381 = -15132376222941642752
u377 = 9586122913090633729
u254 = 4965661367192848881
curves = [("BN254", p_bn, r_bn, u254, "bn"), ("BLS12-381", p_381, r_381, u381, "bls12"),
          ("BLS12-377", p_377, r_377, u377, "bls12")]
cert = {}
for name, p, r, u, kind in curves:
    ok = is_prime(p) and is_prime(r) and p % 3 == 1
    phi12 = (pow(p, 4, r) - pow(p, 2, r) + 1) % r
    ok = ok and (phi12 == 0)
    if kind == "bn":
        t = 6*u*u + 1
        ok = ok and (p + 1 - t == r)
        ok = ok and (4*p - t*t == 3*(6*u*u + 4*u + 1)**2)
    else:
        # BLS12: t = u + 1, #E = p + 1 - t = p - u = r * h
        ok = ok and ((p - u) % r == 0)
        ok = ok and (u % 3 == 1)
    ok = ok and (r % 3 == 1)
    cert[name] = {"ok": bool(ok), "p_bits": p.bit_length(), "r_bits": r.bit_length()}
out['curves'] = cert

# BLS24: r = u^8 - u^4 + 1, p = (u-1)^2 r / 3 + u; find a u with r prime and r | Phi_24(p)
bls24 = None
for u in range(2, 2000):
    r = u**8 - u**4 + 1
    if not is_prime(r): continue
    num = (u - 1)**2 * r
    if num % 3 != 0: continue
    p = num // 3 + u
    if not is_prime(p): continue
    if (pow(p, 8, r) - pow(p, 4, r) + 1) % r == 0:
        bls24 = {"u": u, "p": p, "r": r, "p_bits": p.bit_length(), "r_bits": r.bit_length(),
                 "phi24_div": True, "p_prime": True, "r_prime": True}
        break
out['bls24'] = bls24

# live BN254 curve-point GLV endomorphism: beta^3 = 1 mod p, [lam]P = (beta x, y)
p, r = p_bn, r_bn
beta = None
for g in range(2, 100):
    cand = pow(g, (p - 1)//3, p)
    if cand != 1 and pow(cand, 3, p) == 1:
        beta = cand; break
lam = None
for g in range(2, 100):
    cand = pow(g, (r - 1)//3, r)
    if cand != 1 and (cand*cand + cand + 1) % r == 0:
        lam = cand; break
glv_ok = beta is not None and lam is not None
if glv_ok:
    # find a point on BN254 E: y^2 = x^3 + 3
    P = None
    for xx in range(1, 200):
        rhs = (xx**3 + 3) % p
        if pow(rhs, (p-1)//2, p) == 1:
            yy = pow(rhs, (p+1)//4, p) if p % 4 == 3 else None
            if yy is not None and yy*yy % p == rhs:
                P = (xx, yy); break
    if P is not None:
        # check [lam]P == (beta*x, y) or its square
        L = ec_mul(lam, P, p, 0)
        phiP = ((beta * P[0]) % p, P[1])
        glv_ok = (L == phiP) or (ec_mul((lam*lam) % r, P, p, 0) == phiP)
out['bn254_glv'] = {"beta_cube_1": bool(beta is not None and pow(beta,3,p)==1),
                    "lam_sq_lam_1": bool(lam is not None and (lam*lam+lam+1)%r==0),
                    "endomorphism_ok": bool(glv_ok)}

out['all_checks_passed'] = bool(all(v['ok'] for v in cert.values()) and bls24 is not None and glv_ok)
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
