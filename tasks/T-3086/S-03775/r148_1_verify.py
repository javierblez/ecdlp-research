import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_pts(p, A, B):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + A * x + B) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def ec_add(P, Q, A, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, A, p):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S, A, p)
        S = ec_add(S, S, A, p)
        k >>= 1
    return R

# Find 10 curves with composite order N = h * r where h has small prime factors (e.g. 2, 3, 5)
# and demonstrate exact small-subgroup confinement leaking k mod q for each small factor q | N
curves = []
for p in range(401, 2000):
    if not (is_prime(p) and p % 4 == 3): continue
    N = count_pts(p, 2, 3)
    small_fs = [q for q in (3, 5, 7) if N % q == 0]
    if len(small_fs) >= 2:
        curves.append((p, 2, 3, N, small_fs))
    if len(curves) == 10:
        break
assert len(curves) == 10

rng = random.Random(14801)
leaks = 0
for p, A, B, N, small_fs in curves:
    k_secret = rng.randint(1, N - 1)
    for q in small_fs:
        # Find a point T of exact order q (small subgroup generator)
        T = None
        for x in range(1, p):
            rhs = (x**3 + A * x + B) % p
            y = pow(rhs, (p + 1) // 4, p)
            if (y * y) % p == rhs:
                cand = ec_mul(N // q, (x, y), A, p)
                if cand is not None and ec_mul(q, cand, A, p) is None:
                    T = cand; break
        assert T is not None
        # Victim computes Q_resp = k_secret * T -> attacker brute-forces k mod q in O(q)
        Q_resp = ec_mul(k_secret, T, A, p)
        k_mod_q = next(r for r in range(q) if ec_mul(r, T, A, p) == Q_resp)
        assert k_mod_q == k_secret % q
        # Also verify confinement invariance: (k + m*q)*T == Q_resp
        assert ec_mul(k_secret + 7 * q, T, A, p) == Q_resp
        leaks += 1

print(f"PASS: Small-subgroup confinement leaked {leaks}/{leaks} exact modular secret residues across {len(curves)} composite-order curves.")
