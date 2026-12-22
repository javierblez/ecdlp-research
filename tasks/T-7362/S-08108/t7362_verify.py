#!/usr/bin/env python3
"""T-7362: Jacobian GLV Shamir-trick benchmark on secp256k1 (stdlib only)."""
import hashlib, json, sys, time

MASK = (1 << 64) - 1
SEED = 7362
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
B = 7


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
        k = n.bit_length()
        words = (k + 63) // 64
        while True:
            x = 0
            for _ in range(words):
                x = (x << 64) | self.next()
            x >>= words * 64 - k
            if x < n:
                return x


class Ops:
    __slots__ = ('mul', 'sq', 'add', 'dbl')
    def __init__(self):
        self.mul = self.sq = self.add = self.dbl = 0


def fmul(a, b, p, c=None):
    if c is not None:
        c.mul += 1
    return a * b % p


def fsq(a, p, c=None):
    if c is not None:
        c.sq += 1
    return a * a % p


def jac_double(A, p, c=None):
    if A is None:
        return None
    X, Y, Z = A
    if Z % p == 0 or Y % p == 0:
        return None
    if c is not None:
        c.dbl += 1
    Y2 = fsq(Y, p, c)
    S = 4 * fmul(X, Y2, p, c) % p
    M = 3 * fsq(X, p, c) % p
    X3 = (fsq(M, p, c) - 2 * S) % p
    Y3 = (fmul(M, (S - X3) % p, p, c) - 8 * fsq(Y2, p, c)) % p
    Z3 = 2 * fmul(Y, Z, p, c) % p
    return (X3, Y3, Z3)


def jac_add(A, Bp, p, c=None):
    if A is None:
        return Bp
    if Bp is None:
        return A
    X1, Y1, Z1 = A
    X2, Y2, Z2 = Bp
    if Z1 % p == 0:
        return Bp
    if Z2 % p == 0:
        return A
    Z1sq = fsq(Z1, p, c)
    Z2sq = fsq(Z2, p, c)
    U1 = fmul(X1, Z2sq, p, c)
    U2 = fmul(X2, Z1sq, p, c)
    S1 = fmul(fmul(Y1, Z2sq, p, c), Z2, p, c)
    S2 = fmul(fmul(Y2, Z1sq, p, c), Z1, p, c)
    H = (U2 - U1) % p
    R = (S2 - S1) % p
    if H == 0:
        if R == 0:
            return jac_double(A, p, c)
        return None
    if c is not None:
        c.add += 1
    H2 = fsq(H, p, c)
    H3 = fmul(H, H2, p, c)
    U1H2 = fmul(U1, H2, p, c)
    X3 = (fsq(R, p, c) - H3 - 2 * U1H2) % p
    Y3 = (fmul(R, (U1H2 - X3) % p, p, c) - fmul(S1, H3, p, c)) % p
    Z3 = fmul(fmul(H, Z1, p, c), Z2, p, c)
    return (X3, Y3, Z3)


def jac_mul(k, A, p):
    R, Q = None, A
    while k:
        if k & 1:
            R = jac_add(R, Q, p)
        Q = jac_double(Q, p)
        k >>= 1
    return R


def on_curve(A, p, b):
    if A is None:
        return True
    X, Y, Z = A
    z2 = Z * Z % p
    z6 = z2 * z2 % p * z2 % p
    return (Y * Y - (X * X % p * X + b * z6)) % p == 0


def proj_eq(A, Bp, p):
    if A is None or Bp is None:
        return A is None and Bp is None
    X1, Y1, Z1 = A
    X2, Y2, Z2 = Bp
    if Z1 % p == 0 or Z2 % p == 0:
        return (Z1 % p == 0) and (Z2 % p == 0)
    Z2sq, Z1sq = Z2 * Z2 % p, Z1 * Z1 % p
    return (X1 * Z2sq - X2 * Z1sq) % p == 0 and \
           (Y1 * Z2sq % p * Z2 - Y2 * Z1sq % p * Z1) % p == 0


def neg(Pt, p):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p, Pt[2])


def phi(Pt, omega, p):
    if Pt is None:
        return None
    return (omega * Pt[0] % p, Pt[1] % p, Pt[2] % p)


def sqrt_mod(a, p):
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


def find_omega(p):
    h = 2
    while True:
        w = pow(h, (p - 1) // 3, p)
        if w != 1:
            assert pow(w, 3, p) == 1 and (w * w + w + 1) % p == 0
            return w
        h += 1


def nearest_div(a, b):
    # nearest integer to a/b, b > 0
    return (2 * a + b) // (2 * b)


def gauss_reduce(v1, v2):
    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]
    while True:
        if dot(v2, v2) < dot(v1, v1):
            v1, v2 = v2, v1
        n1 = dot(v1, v1)
        if n1 == 0:
            break
        q = nearest_div(dot(v1, v2), n1)
        if q == 0:
            break
        v2 = (v2[0] - q * v1[0], v2[1] - q * v1[1])
    return v1, v2


def glv_basis(n, lam):
    # L = {(x,y): x + y*lam == 0 mod n}
    v1, v2 = gauss_reduce((n, 0), (-lam % n, 1))
    det = v1[0] * v2[1] - v2[0] * v1[1]
    if det < 0:
        v2 = (-v2[0], -v2[1])
        det = -det
    assert det == n
    assert (v1[0] + v1[1] * lam) % n == 0
    assert (v2[0] + v2[1] * lam) % n == 0
    return v1, v2


def glv_split(k, n, lam, basis):
    (a1, b1), (a2, b2) = basis
    D = a1 * b2 - a2 * b1
    c1 = nearest_div(k * b2, D)
    c2 = nearest_div(-k * b1, D)
    x1 = c1 * a1 + c2 * a2
    x2 = c1 * b1 + c2 * b2
    k1, k2 = k - x1, -x2
    assert (k1 + k2 * lam - k) % n == 0
    return k1, k2


def mul_binary(k, Gj, p, c=None):
    bits = bin(k)[3:]
    R = Gj
    for bit in bits:
        R = jac_double(R, p, c)
        if bit == '1':
            R = jac_add(R, Gj, p, c)
    return R


def mul_glv_shamir(k1, k2, Gj, phiG, p, c=None):
    Q1 = Gj if k1 >= 0 else neg(Gj, p)
    Q2 = phiG if k2 >= 0 else neg(phiG, p)
    a, b = abs(k1), abs(k2)
    Q12 = jac_add(Q1, Q2, p, c)
    nbits = max(a.bit_length(), b.bit_length())
    R = None
    for i in range(nbits - 1, -1, -1):
        if R is not None:
            R = jac_double(R, p, c)
        ba, bb = (a >> i) & 1, (b >> i) & 1
        if ba or bb:
            addend = Q12 if (ba and bb) else (Q1 if ba else Q2)
            R = addend if R is None else jac_add(R, addend, p, c)
    return R


def main():
    t0 = time.perf_counter()
    assert P % 3 == 1 and (GY * GY - (GX ** 3 + B)) % P == 0
    Gj = (GX, GY, 1)
    assert jac_mul(N, Gj, P) is None
    omega = find_omega(P)
    phiG = phi(Gj, omega, P)
    assert on_curve(phiG, P, B)
    s = sqrt_mod(N - 3, N)          # sqrt(-3) mod n
    inv2 = (N + 1) // 2
    roots = [((-1 + s) * inv2) % N, ((-1 - s) * inv2) % N]
    lam = None
    for cand in roots:
        assert (cand * cand + cand + 1) % N == 0
        if proj_eq(jac_mul(cand, Gj, P), phiG, P):
            lam = cand
            break
    assert lam is not None and lam != 1
    basis = glv_basis(N, lam)
    rng = SplitMix64(SEED)
    scalars = []
    while len(scalars) < 50:
        k = rng.randbelow(N - 1) + 1
        if k.bit_length() == 256:
            scalars.append(k)
    base = {'dbl': 0, 'add': 0, 'mul': 0, 'sq': 0}
    glv = {'dbl': 0, 'add': 0, 'mul': 0, 'sq': 0}
    ok = 0
    max_k1_bits = max_k2_bits = 0
    hashes = hashlib.sha256()
    for k in scalars:
        k1, k2 = glv_split(k, N, lam, basis)
        max_k1_bits = max(max_k1_bits, abs(k1).bit_length())
        max_k2_bits = max(max_k2_bits, abs(k2).bit_length())
        c0, c1 = Ops(), Ops()
        r0 = mul_binary(k, Gj, P, c0)
        c1.mul += 1                 # cost of phi(G) CM endomorphism
        r1 = mul_glv_shamir(k1, k2, Gj, phiG, P, c1)
        eq = proj_eq(r0, r1, P) and on_curve(r0, P, B) and on_curve(r1, P, B)
        ok += eq
        for name, c in (('base', c0), ('glv', c1)):
            tgt = base if name == 'base' else glv
            tgt['dbl'] += c.dbl
            tgt['add'] += c.add
            tgt['mul'] += c.mul
            tgt['sq'] += c.sq
        hashes.update(('%d,%d,%d\n' % (k, k1, k2)).encode())
    ratios = {}
    for key in ('dbl', 'add', 'mul', 'sq'):
        ratios[key + '_speedup'] = round(base[key] / glv[key], 4) if glv[key] else None
        ratios[key + '_saved_pct'] = round(100.0 * (base[key] - glv[key]) / base[key], 2)
    base_field = base['mul'] + base['sq']
    glv_field = glv['mul'] + glv['sq']
    ratios['field_mul_plus_sq_speedup'] = round(base_field / glv_field, 4)
    ratios['field_mul_plus_sq_saved_pct'] = round(100.0 * (base_field - glv_field) / base_field, 2)
    elapsed = round(time.perf_counter() - t0, 3)
    summary = {
        'ok': True, 'task': 'T-7362', 'scalars_checked': 50, 'scalars_ok': ok,
        'scalars_bitlength_256': True, 'exact_projective_equality': ok == 50,
        'curve': 'secp256k1', 'omega': hex(omega), 'lambda': hex(lam),
        'basis_v1': list(basis[0]), 'basis_v2': list(basis[1]),
        'max_abs_k1_bits': max_k1_bits, 'max_abs_k2_bits': max_k2_bits,
        'baseline_ops': base, 'glv_ops': glv, 'speedups': ratios,
        'transcript_sha256': hashes.hexdigest(),
        'method': 'single-scalar Jacobian double-and-add vs 2D GLV Shamir trick (binary joint)',
        'stdlib_only': True, 'elapsed_s': elapsed, 'no_sub_sqrt_claim': True,
    }
    print(json.dumps(summary, sort_keys=True))
    return 0 if ok == 50 and elapsed < 60.0 else 1


if __name__ == '__main__':
    sys.exit(main())
