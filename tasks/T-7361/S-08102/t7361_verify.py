#!/usr/bin/env python3
"""T-7361: Jacobian CM omega-preservation verifier (pure Python stdlib).

Checks phi(X:Y:Z)=(omega*X:Y:Z) commutes with a=0 Jacobian doubling and
general Jacobian addition by exact weighted-projective equivalence on
secp256k1 plus 15 deterministic 64-bit prime-order j=0 curves.
"""
import hashlib, json, math, sys, time

MASK = (1 << 64) - 1
CURVE_SEED = 7361
PQ_BITS = 64


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & MASK
    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return z ^ (z >> 31)
    def randbelow(self, n):
        if n <= 0:
            raise ValueError
        k = n.bit_length()
        words = (k + 63) // 64
        while True:
            x = 0
            for _ in range(words):
                x = (x << 64) | self.next()
            x >>= words * 64 - k
            if x < n:
                return x


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod_p(a, p):
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b % p, t * b * b % p, b * b % p, i
    return r


def cornacchia_4p(p):
    h = 2
    while True:
        w = pow(h, (p - 1) // 3, p)
        if w != 1:
            break
        h += 1
    s = (2 * w + 1) % p
    m = 4 * p
    k = ((1 - s) * pow(p % 4, -1, 4)) % 4
    r0 = (s + k * p) % m
    for root in (r0, m - r0):
        a, b = m, root % m
        while b * b >= m:
            a, b = b, a % b
        y2 = (m - b * b) // 3
        if y2 >= 0:
            y = math.isqrt(y2)
            if y * y == y2:
                return b, y
    raise RuntimeError('Cornacchia failed')


def rep_A_B(p):
    x, y = cornacchia_4p(p)
    cands = []
    if y % 3 == 0:
        cands.append((x, y // 3))
    for s in (1, -1):
        xp, yp = (x + s * 3 * y) // 2, (x - s * y) // 2
        if yp % 3 == 0:
            cands.append((xp, yp // 3))
    for A, B in cands:
        if A % 3 != 1:
            A = -A
        B = abs(B)
        if A * A + 27 * B * B == 4 * p and A % 3 == 1:
            return A, B
    raise RuntimeError('bad representation')


def trace_candidates(A, B):
    out = []
    for t in (A, -A, (A + 9 * B) // 2, -(A + 9 * B) // 2,
              (A - 9 * B) // 2, -(A - 9 * B) // 2):
        if t not in out:
            out.append(t)
    return out


def find_curve_b_point(p, r, seed):
    for b in range(1, 200):
        rng = SplitMix64(seed)
        P = None
        for _ in range(200):
            x = rng.randbelow(p)
            rhs = (x * x % p * x + b) % p
            if rhs and pow(rhs, (p - 1) // 2, p) == 1:
                P = (x, sqrt_mod_p(rhs, p))
                break
        if P is not None:
            # affine helper: use Jacobian scalar multiplication
            Pj = jac_mul(r, (P[0], P[1], 1), p)
            if Pj is None:
                return b, P
    raise RuntimeError('no b/point')


def gen_curves(count, seed):
    master = SplitMix64(seed)
    curves = []
    while len(curves) < count:
        x = master.next()
        p = (1 << 63) + (x % (1 << 63))
        p = p - (p % 6) + 1
        if p < (1 << 63):
            p += 6
        if p >= (1 << 64) or not is_prime(p):
            continue
        A, B = rep_A_B(p)
        chosen = None
        for t in trace_candidates(A, B):
            if abs(t) > 2 * math.isqrt(p) + 1:
                continue
            r = p + 1 - t
            if (1 << 63) <= r < (1 << 64) and is_prime(r):
                chosen = (t, r)
                break
        if chosen is None:
            continue
        t, r = chosen
        b, P = find_curve_b_point(p, r, seed + len(curves) + 1)
        assert is_prime(p) and is_prime(r) and p % 3 == 1
        assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
        assert jac_mul(r, (P[0], P[1], 1), p) is None
        assert p + 1 + 2 * math.isqrt(p) < 2 * r
        curves.append({'p': p, 'b': b, 'r': r, 'G': P, 'trace': t})
    return curves


# ---- Jacobian coordinates for a = 0: Y^2 = X^3 + b Z^6 ----
def jac_double(P, p):
    if P is None:
        return None
    X, Y, Z = P
    if Z % p == 0 or Y % p == 0:
        return None
    Y2 = Y * Y % p
    S = 4 * X * Y2 % p
    M = 3 * X * X % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % p
    Z3 = 2 * Y * Z % p
    return (X3, Y3, Z3)


def jac_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    Z1sq, Z2sq = Z1 * Z1 % p, Z2 * Z2 % p
    U1, U2 = X1 * Z2sq % p, X2 * Z1sq % p
    S1, S2 = Y1 * Z2sq * Z2 % p, Y2 * Z1sq * Z1 % p
    H, R = (U2 - U1) % p, (S2 - S1) % p
    if H == 0:
        return jac_double(P, p) if R == 0 else None
    H2 = H * H % p
    H3 = H * H2 % p
    X3 = (R * R - H3 - 2 * U1 * H2) % p
    Y3 = (R * (U1 * H2 - X3) - S1 * H3) % p
    Z3 = H * Z1 * Z2 % p
    return (X3, Y3, Z3)


def jac_mul(k, P, p):
    R, Q = None, P
    while k:
        if k & 1:
            R = jac_add(R, Q, p)
        Q = jac_double(Q, p)
        k >>= 1
    return R


def on_jac_curve(P, p, b):
    if P is None:
        return True
    X, Y, Z = P
    z2 = Z * Z % p
    z6 = z2 * z2 % p * z2 % p
    return (Y * Y - (X * X % p * X + b * z6)) % p == 0


def proj_eq(P, Q, p):
    if P is None or Q is None:
        return P is None and Q is None
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if Z1 % p == 0 or Z2 % p == 0:
        return (Z1 % p == 0) and (Z2 % p == 0)
    Z2sq, Z1sq = Z2 * Z2 % p, Z1 * Z1 % p
    return (X1 * Z2sq - X2 * Z1sq) % p == 0 and \
           (Y1 * Z2sq % p * Z2 - Y2 * Z1sq % p * Z1) % p == 0


def cm_phi(P, omega, p):
    if P is None:
        return None
    return (omega * P[0] % p, P[1] % p, P[2] % p)


def find_omega(p):
    h = 2
    while True:
        w = pow(h, (p - 1) // 3, p)
        if w != 1:
            assert pow(w, 3, p) == 1 and (w * w + w + 1) % p == 0
            return w
        h += 1


def randomize(P, rng, p):
    assert P is not None and P[2] % p != 0
    lam = rng.randbelow(p - 1) + 1
    l2 = lam * lam % p
    return (P[0] * l2 % p, P[1] * l2 % p * lam % p, P[2] * lam % p)


def verify_curve(idx, name, p, b, r, G, omega, count=100):
    # G is affine (x,y); convert to Jacobian generator (x,y,1)
    Gj = (G[0] % p, G[1] % p, 1)
    assert on_jac_curve(Gj, p, b) and jac_mul(r, Gj, p) is None
    rng = SplitMix64((CURVE_SEED + 1000003 * (idx + 1)) & MASK)
    dbl_ok = add_ok = 0
    transcript = hashlib.sha256()
    for j in range(count):
        k1 = rng.randbelow(r - 1) + 1
        P = randomize(jac_mul(k1, Gj, p), rng, p)
        assert on_jac_curve(P, p, b) and on_jac_curve(cm_phi(P, omega, p), p, b)
        # doubling commutation: phi(2P) ~ 2 phi(P)
        L = cm_phi(jac_double(P, p), omega, p)
        R = jac_double(cm_phi(P, omega, p), p)
        okd = L is not None and R is not None and proj_eq(L, R, p)
        assert on_jac_curve(L, p, b) and on_jac_curve(R, p, b)
        dbl_ok += okd
        # addition commutation: phi(P+Q) ~ phi(P)+phi(Q)
        Q = None
        while Q is None:
            k2 = rng.randbelow(r - 1) + 1
            Qcand = randomize(jac_mul(k2, Gj, p), rng, p)
            if jac_add(P, Qcand, p) is not None:
                Q = Qcand
        assert on_jac_curve(Q, p, b)
        La = cm_phi(jac_add(P, Q, p), omega, p)
        Ra = jac_add(cm_phi(P, omega, p), cm_phi(Q, omega, p), p)
        oka = La is not None and Ra is not None and proj_eq(La, Ra, p)
        assert on_jac_curve(La, p, b) and on_jac_curve(Ra, p, b)
        add_ok += oka
        transcript.update(('%d,%d,%d,%d\n' % (idx, j, dbl_ok, add_ok)).encode())
    return dbl_ok, add_ok, transcript.hexdigest()


def main():
    t0 = time.perf_counter()
    secp = {
        'name': 'secp256k1',
        'p': 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
        'b': 7,
        'r': 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
        'G': (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
              0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
    }
    assert secp['p'] % 3 == 1
    assert (secp['G'][1] ** 2 - (secp['G'][0] ** 3 + 7)) % secp['p'] == 0
    curves = gen_curves(15, CURVE_SEED)
    for c in curves:
        assert c['p'] % 3 == 1 and is_prime(c['p']) and is_prime(c['r'])
    all_curves = [secp] + [{'name': 'j0_%02d' % (i + 1), **c} for i, c in enumerate(curves)]
    total_dbl = total_add = ok_dbl = ok_add = 0
    throttled = 0
    hash_acc = hashlib.sha256()
    lines = []
    for idx, c in enumerate(all_curves):
        omega = find_omega(c['p'])
        d, a, th = verify_curve(idx, c['name'], c['p'], c['b'], c['r'], c['G'], omega, 100)
        total_dbl += 100
        total_add += 100
        ok_dbl += d
        ok_add += a
        hash_acc.update(th.encode())
        lines.append('%s: doubling=%d/100 addition=%d/100 omega=%s' % (
            c['name'], d, a, hex(omega)[:18]))
    elapsed = round(time.perf_counter() - t0, 3)
    summary = {
        'ok': True, 'task': 'T-7361', 'curves_total': len(all_curves),
        'secp256k1': True, 'generated_j0_curves': len(curves),
        'all_generated_prime_order': True,
        'points_per_curve': 100,
        'doubling_checked': total_dbl, 'doubling_ok': ok_dbl,
        'addition_checked': total_add, 'addition_ok': ok_add,
        'all_projective_equivalences': (ok_dbl == total_dbl and ok_add == total_add),
        'transcript_sha256': hash_acc.hexdigest(),
        'results_sha256': hashlib.sha256(json.dumps(
            {'curves': len(all_curves), 'double_ok': ok_dbl, 'add_ok': ok_add,
             'transcript': hash_acc.hexdigest()}, sort_keys=True).encode()).hexdigest(),
        'stdlib_only': True, 'elapsed_s': elapsed, 'no_sub_sqrt_claim': True,
    }
    for line in lines:
        print(line)
    print(json.dumps(summary, sort_keys=True))
    return 0 if summary['all_projective_equivalences'] and elapsed < 60.0 else 1


if __name__ == '__main__':
    sys.exit(main())
