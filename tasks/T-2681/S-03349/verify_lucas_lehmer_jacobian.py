#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Lucas-Lehmer Mersenne test, Baillie-PSW Lucas norm, & Jacobian doubling."""
import json
import time

t0 = time.perf_counter()

# 1. Lucas-Lehmer Mersenne primality tests for p in {3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127}
#    plus composite p = 11 (M_11 = 2047 = 23*89 must be nonzero!)
def lucas_lehmer_residue(p):
    M = (1 << p) - 1
    s = 4
    for _ in range(p - 2):
        s = (s * s - 2) % M
    return s

mersenne_primes = [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127]
ll_ok = all(lucas_lehmer_residue(p) == 0 for p in mersenne_primes) and (lucas_lehmer_residue(11) != 0)

# 2. Baillie-PSW Lucas sequence (U_n, V_n) quadratic norm identity V_n^2 - D*U_n^2 = 4*Q^n for n=0..30
P_L, Q_L = 5, -3
D_L = P_L * P_L - 4 * Q_L
U, V = [0, 1], [2, P_L]
for _ in range(29):
    U.append(P_L * U[-1] - Q_L * U[-2])
    V.append(P_L * V[-1] - Q_L * V[-2])
lucas_norm_ok = all(
    V[n] * V[n] - D_L * U[n] * U[n] == 4 * (Q_L ** n) and V[n] == 2 * U[n + 1] - P_L * U[n]
    for n in range(30)
)

# 3. Jacobian doubling on secp256k1-like curve y^2 = x^3 + 3*x + 7 mod 1009 across 40 points + scaling invariance
P_EC = 1009
A_EC, B_EC = 3, 7
jac_pts = []
for x in range(P_EC):
    rhs = (x**3 + A_EC * x + B_EC) % P_EC
    for y in range(1, P_EC):
        if (y * y) % P_EC == rhs:
            jac_pts.append((x, y, 1))
            break
    if len(jac_pts) == 40:
        break

jac_ok = True
for idx, (x0, y0, _) in enumerate(jac_pts):
    lam = (idx + 2) % P_EC
    X1 = (lam * lam * x0) % P_EC
    Y1 = (lam * lam * lam * y0) % P_EC
    Z1 = lam
    # Verify scaling invariance
    if (Y1 * Y1 - (X1**3 + A_EC * X1 * pow(Z1, 4, P_EC) + B_EC * pow(Z1, 6, P_EC))) % P_EC != 0:
        jac_ok = False
    M = (3 * X1 * X1 + A_EC * pow(Z1, 4, P_EC)) % P_EC
    S = (4 * X1 * Y1 * Y1) % P_EC
    X3 = (M * M - 2 * S) % P_EC
    Y3 = (M * (S - X3) - 8 * pow(Y1, 4, P_EC)) % P_EC
    Z3 = (2 * Y1 * Z1) % P_EC
    if (Y3 * Y3 - (X3**3 + A_EC * X3 * pow(Z3, 4, P_EC) + B_EC * pow(Z3, 6, P_EC))) % P_EC != 0:
        jac_ok = False

elapsed = time.perf_counter() - t0
out = {
    "all_checks_passed": bool(ll_ok and lucas_norm_ok and jac_ok),
    "no_sub_sqrt_claim": True,
    "lucas_lehmer_11_mersenne_ok": ll_ok,
    "lucas_norm_30_ok": lucas_norm_ok,
    "jacobian_double_40_ok": jac_ok,
    "elapsed_s": round(elapsed, 4),
}
print(json.dumps(out))
assert out["all_checks_passed"]
