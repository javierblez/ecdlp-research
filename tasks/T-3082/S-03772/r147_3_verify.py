import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_pts(p, B):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + B) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S, p)
        S = ec_add(S, S, p)
        k >>= 1
    return R

curves = []
for p in range(701, 3000):
    if is_prime(p) and p % 4 == 3:
        n = count_pts(p, 7)
        if is_prime(n):
            curves.append((p, 7, n))
    if len(curves) == 5:
        break

rng = random.Random(14703)
steps_full, steps_neg = 0, 0
for p, B, n in curves:
    assert 2 * (n // 2) <= n
    G = next((x, pow((x**3 + B) % p, (p + 1) // 4, p))
             for x in range(1, p) if pow(pow((x**3 + B) % p, (p + 1) // 4, p), 2, p) == (x**3 + B) % p)
    for _ in range(5):
        k_secret = rng.randint(1, n - 1)
        Q = ec_mul(k_secret, G, p)
        for use_neg in (False, True):
            found = None
            tot = 0
            for _ in range(10):
                steps = [(rng.randint(1, n - 1), rng.randint(1, n - 1)) for _ in range(16)]
                step_pts = [ec_add(ec_mul(a, G, p), ec_mul(b, Q, p), p) for a, b in steps]
                seen = {}
                a, b = rng.randint(1, n - 1), rng.randint(1, n - 1)
                X = ec_add(ec_mul(a, G, p), ec_mul(b, Q, p), p)
                for _ in range(500):
                    tot += 1
                    if use_neg and X is not None and X[1] > p - X[1]:
                        key, sgn = (X[0], p - X[1]), -1
                    else:
                        key, sgn = X, 1
                    ca, cb = (a * sgn) % n, (b * sgn) % n
                    if key in seen:
                        a0, b0 = seen[key]
                        for num, den in [((a0 - ca) % n, (cb - b0) % n), ((a0 + ca) % n, (-(b0 + cb)) % n)]:
                            if den != 0:
                                d = (num * pow(den, n - 2, n)) % n
                                if ec_mul(d, G, p) == Q:
                                    found = d; break
                        if found is not None: break
                    else:
                        seen[key] = (ca, cb)
                    idx = (key[0] if key is not None else 0) & 15
                    X = ec_add(X, step_pts[idx], p)
                    a, b = (a + steps[idx][0]) % n, (b + steps[idx][1]) % n
                if found is not None: break
            assert found == k_secret
            if use_neg: steps_neg += tot
            else: steps_full += tot

ratio = steps_full / steps_neg
assert ratio > 1.15, f"Expected negation-map speedup, got ratio={ratio:.2f}"
print(f"PASS: Negation-map Pollard-Rho solved 25/25 instances across 5 curves with {ratio:.2f}x step reduction ({steps_full} -> {steps_neg}).")
