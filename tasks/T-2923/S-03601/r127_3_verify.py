#!/usr/bin/env python3
import hashlib, random

def is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p: return True
        if n % p == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else:
            return False
    return True

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def sqrt_mod(rhs, p):
    if rhs == 0: return 0
    if p % 4 == 3: return pow(rhs, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    c = pow(z, q, p); t = pow(rhs, q, p); m = s; y = pow(rhs, (q + 1) // 2, p)
    while t != 1:
        i = 1; tmp = (t * t) % p
        while tmp != 1: tmp = (tmp * tmp) % p; i += 1
        b_ts = pow(c, 1 << (m - i - 1), p)
        m = i; c = (b_ts * b_ts) % p; t = (t * c) % p; y = (y * b_ts) % p
    return y

def discover_curves(count=10):
    curves = []
    p = 1511
    while len(curves) < count:
        if is_prime(p):
            for a, b in ((1, 3), (2, 5), (3, 7), (1, 7), (2, 3)):
                if (4 * a**3 + 27 * b**2) % p == 0: continue
                n = 1
                for x in range(p):
                    rhs = (x * x * x + a * x + b) % p
                    if rhs == 0: n += 1
                    elif pow(rhs, (p - 1) // 2, p) == 1: n += 2
                if is_prime(n) and n != p:
                    # find generator
                    for x in range(1, p):
                        rhs = (x * x * x + a * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            G = (x, sqrt_mod(rhs, p))
                            if ec_mul(n, G, a, p) is None:
                                curves.append((p, a, b, n, G))
                                break
                    break
        p += 2
    return curves

def H_int(tag, s, r):
    return int.from_bytes(hashlib.sha256(f"{tag}:{s}".encode()).digest(), "big") % r

def main():
    rng = random.Random(20261273)
    curves = discover_curves(10)
    assert len(curves) == 10
    total_sigs = 0
    pairs = [(1, 2), (1, 3), (2, 3)]
    for idx, (p, a, b, r, G) in enumerate(curves):
        # 2-of-3 Shamir polynomial f(x) = s0 + s1 * x mod r
        s0 = rng.randrange(1, r)
        s1 = rng.randrange(1, r)
        Y = ec_mul(s0, G, a, p)
        shares = {i: (s0 + s1 * i) % r for i in (1, 2, 3)}
        for i, j in pairs:
            # Lagrange coefficients at x=0
            lam_i = (j * pow((j - i) % r, r - 2, r)) % r
            lam_j = (i * pow((i - j) % r, r - 2, r)) % r
            assert (lam_i * shares[i] + lam_j * shares[j]) % r == s0
            # Nonces & binding factors
            d_i, e_i = rng.randrange(1, r), rng.randrange(1, r)
            d_j, e_j = rng.randrange(1, r), rng.randrange(1, r)
            D_i, E_i = ec_mul(d_i, G, a, p), ec_mul(e_i, G, a, p)
            D_j, E_j = ec_mul(d_j, G, a, p), ec_mul(e_j, G, a, p)
            msg = f"frost-curve-{idx}-pair-{i}-{j}"
            rho_i = H_int("rho", f"{i}:{msg}:{D_i}:{E_i}:{D_j}:{E_j}", r)
            rho_j = H_int("rho", f"{j}:{msg}:{D_i}:{E_i}:{D_j}:{E_j}", r)
            R_i = ec_add(D_i, ec_mul(rho_i, E_i, a, p), a, p)
            R_j = ec_add(D_j, ec_mul(rho_j, E_j, a, p), a, p)
            R = ec_add(R_i, R_j, a, p)
            # Check Lean theorem identity for group nonce
            k_eff = ((d_i + rho_i * e_i) + (d_j + rho_j * e_j)) % r
            assert R == ec_mul(k_eff, G, a, p)
            c = H_int("chal", f"{R}:{Y}:{msg}", r)
            z_i = (d_i + rho_i * e_i + c * lam_i * shares[i]) % r
            z_j = (d_j + rho_j * e_j + c * lam_j * shares[j]) % r
            z = (z_i + z_j) % r
            lhs = ec_mul(z, G, a, p)
            rhs = ec_add(R, ec_mul(c, Y, a, p), a, p)
            assert lhs == rhs
            total_sigs += 1
    print(f"PASS: R127.3 verified {total_sigs}/30 end-to-end 2-of-3 FROST threshold Schnorr signatures across all 3 signer pairs on 10 certified prime-order curves")

if __name__ == "__main__":
    main()
