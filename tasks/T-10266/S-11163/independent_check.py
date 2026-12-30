#!/usr/bin/env python3
"""
INDEPENDENT verification of the T-10266 counterexample.
Does NOT import verify_kummer.py. Fresh implementation.

Claim to verify: on E/F_101 : y^2 = x^3 + x + 32,
#E = 101 (prime), N = 50, for n = 40 there exist A, B of degree <= 22
(not both zero) over F_101 with A(x_i) - sigma_40(x_i) B(x_i) = 0 for all
x_i in X (the 50 Kummer-line x-coordinates). Since floor(N/2)-2 = 23,
this gives deg_rat(sigma_40) <= 22 < 23 -> refutes the hypothesis.
"""
import math

p = 101
a = 1
b = 32


def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    r = pow(x, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    return ((m * m - x1 - x2) % p, (m * (x1 - x3 if False else x1) - y1) % p if False else (m * (x1 - ((m * m - x1 - x2) % p)) - y1) % p)


# The ec_add above is convoluted; rewrite cleanly:
def ec_add2(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    # double-and-add
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add2(R, addend, a, p)
        addend = ec_add2(addend, addend, a, p)
        k >>= 1
    return R


# curve order
s = 0
for x in range(p):
    f = (x * x * x + a * x + b) % p
    s += legendre(f, p)
r = p + 1 + s
t = p + 1 - r
print(f"#E = {r}, prime={is_prime(r)}, t={t}, |t|={abs(t)} < sqrt(2p)={math.sqrt(2*p):.3f}: {abs(t) < math.sqrt(2*p)}")
assert is_prime(r) and abs(t) < math.sqrt(2 * p)
assert a % p != 0 and b % p != 0  # j notin {0,1728}
assert (4 * a * a * a + 27 * b * b) % p != 0  # nonsingular

N = (r - 1) // 2
print(f"N = {N}, floor(N/2)-2 = {N//2 - 2}")

# generator
P = None
for x in range(p):
    f = (x * x * x + a * x + b) % p
    if legendre(f, p) == 1:
        P = (x, pow(f, (p + 1) // 4, p) if p % 4 == 3 else None)
        break
# use tonelli for safety
def ts(a, p):
    a %= p
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s2 = 0
    while q % 2 == 0:
        q //= 2
        s2 += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, tt, rr = s2, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while True:
        if tt == 1:
            return rr
        i = 1
        tmp = tt * tt % p
        while tmp != 1:
            i += 1
            tmp = tmp * tmp % p
        bb = c
        for _ in range(m - i - 1):
            bb = bb * bb % p
        rr = rr * bb % p
        c = bb * bb % p
        tt = tt * c % p
        m = i

P = None
for x in range(p):
    f = (x * x * x + a * x + b) % p
    if legendre(f, p) == 1:
        P = (x, ts(f, p))
        break
assert P is not None
print("generator P =", P)

# xvals[k] = x(kP), k=1..N
xvals = [0] * N
cur = P
xvals[0] = cur[0]
for k in range(2, N + 1):
    cur = ec_add2(cur, P, a, p)
    assert cur is not None
    xvals[k - 1] = cur[0]
assert len(set(xvals)) == N, "x-coords not distinct"
print("x-coords distinct:", len(set(xvals)) == N)

# x -> index map
x2k = {xvals[i]: i + 1 for i in range(N)}

# Counterexample coefficients (from verify_kummer.py)
A = [2, 40, 14, 65, 26, 15, 12, 46, 53, 46, 73, 62, 9, 0, 97, 62, 32, 56,
     47, 36, 8, 45, 0]
B = [36, 37, 79, 28, 39, 86, 71, 33, 0, 79, 26, 26, 86, 17, 39, 34, 13, 6,
     75, 12, 1, 0, 0]
d = 22
assert len(A) == d + 1 and len(B) == d + 1
assert any(A) and any(B)  # not both zero

n = 40
violations = 0
for k in range(1, N + 1):
    xk = xvals[k - 1]
    # sigma_40(x(kP)) = x(40 * kP) via direct scalar multiplication
    R = ec_mul(40, ec_mul(k, P, a, p), a, p)  # 40*(kP)
    sig = R[0]
    # cross-check with index-reduction trick
    m = (40 * k) % r
    if m > N:
        m = r - m
    assert sig == xvals[m - 1], f"sigma mismatch at k={k}: {sig} vs {xvals[m-1]}"
    # interpolant check: A(xk) == sig * B(xk)
    Av = sum(A[j] * pow(xk, j, p) for j in range(d + 1)) % p
    Bv = sum(B[j] * pow(xk, j, p) for j in range(d + 1)) % p
    if Av != (sig * Bv) % p:
        violations += 1
        print(f"VIOLATION at k={k}: A={Av} sig*B={(sig*Bv)%p}")

print(f"violations = {violations} / {N}")
print(f"deg_rat(sigma_40) <= {d} = floor(N/2)-3 < {N//2 - 2} = floor(N/2)-2")
print("COUNTEREXAMPLE VERIFIED" if violations == 0 else "COUNTEREXAMPLE FAILED")
