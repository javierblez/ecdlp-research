#!/usr/bin/env python3
"""T-10541: Small-x factor-base decorrelation across F_p-rational Velu
3-isogenies on deterministic non-anomalous prime-order curves.

Pure standard library. For each p in {10007, 12007, 15013, 18013, 20011,
25013}, attempt to select the smallest b >= 1 with Delta = -16(4 + 27 b^2)
!= 0 mod p, r = #E_p(F_p) prime with r != p, and
psi_3(x) = 3x^4 + 6x^2 + 12bx - 1 having a root in F_p; x0 is the smallest
root. Build the Velu 3-isogeny t = 6x0^2 + 2, u = 4(x0^3 + x0 + b),
w = u + x0 t, a' = 1 - 5t, b' = b - 7w,
phi_x(x) = x + t/(x-x0) + u/(x-x0)^2. Verify #E'(F_p) = r and that phi_x is
a bijection X(E_p) -> X(E'_p) with zero exceptions. Compute at
B = floor(p/4): N, n1, n2, O_p, mu_p, sigma_p, z_p, pooled Stouffer Z,
Pearson rho_p on (x, phi_x(x)) over X(E_p), and z_corr_p = rho_p sqrt(N-1).

Structural obstruction: when p == 2 (mod 3), no curve E/F_p of prime order
r > 3 with r != p can have a root of psi_3 in F_p. Indeed, a root x0 in F_p
with y0^2 = x0^3 + x0 + b would give either y0 in F_p (an F_p-rational point
of order 3, forcing 3 | r and hence r = 3) or y0 not in F_p (Frobenius acts
as -1 on that order-3 point). In the latter case the Frobenius eigenvalues on
E[3] are -1 and -p mod 3, so trace a satisfies a == -1 - p (mod 3) and
r = p + 1 - a == 2(p + 1) == 0 (mod 3), again forcing r = 3. Hasse's bound
gives r >= p + 1 - 2 sqrt(p) > 3 for p >= 7. Thus p == 2 (mod 3) is
infeasible. The script also exhaustively confirms the obstruction on p = 101.
"""

import json
import math
import sys

PRIMES = [10007, 12007, 15013, 18013, 20011, 25013]


def is_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def qr_set(p):
    """Set of nonzero quadratic residues modulo p."""
    return {i * i % p for i in range(1, p)}


def curve_order(a, b, p, qr):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif rhs in qr:
            cnt += 2
    return cnt


def psi3_roots(b, p):
    roots = []
    for x in range(p):
        x2 = x * x % p
        x4 = x2 * x2 % p
        if (3 * x4 + 6 * x2 + 12 * b * x - 1) % p == 0:
            roots.append(x)
    return roots


def find_curve(p, qr):
    """Smallest b >= 1 with nonsingular E, prime order r != p, psi_3 root."""
    for b in range(1, p):
        if (4 + 27 * b * b) % p == 0:
            continue
        r = curve_order(1, b, p, qr)
        if not is_prime(r) or r == p:
            continue
        roots = psi3_roots(b, p)
        if not roots:
            continue
        x0 = min(roots)
        return b, r, x0, roots
    return None


def x_set(a, b, p, qr):
    """Distinct x-coordinates of E(F_p) \\ {O}."""
    xs = set()
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0 or rhs in qr:
            xs.add(x)
    return xs


def inv(a, p):
    return pow(a % p, p - 2, p)


def pearson_exact(xs, ys):
    """Exact-integer Pearson correlation converted to float."""
    n = len(xs)
    sx = sum(xs)
    sy = sum(ys)
    sxx = sum(x * x for x in xs)
    syy = sum(y * y for y in ys)
    sxy = sum(x * y for x, y in zip(xs, ys))
    num = n * sxy - sx * sy
    dx = n * sxx - sx * sx
    dy = n * syy - sy * sy
    if dx <= 0 or dy <= 0:
        return float("nan")
    return num / math.sqrt(dx * dy)


def analyze(p, qr):
    b, r, x0, roots = find_curve(p, qr)
    t = (6 * x0 * x0 + 2) % p
    u = (4 * ((x0 * x0 * x0 + x0 + b) % p)) % p
    w = (u + x0 * t) % p
    ap = (1 - 5 * t) % p
    bp = (b - 7 * w) % p
    disc = (4 * ap * ap * ap + 27 * bp * bp) % p
    assert disc != 0, "E' singular"

    rp = curve_order(ap, bp, p, qr)
    assert rp == r, (p, rp, r)

    X = x_set(1, b, p, qr)
    Xp = x_set(ap, bp, p, qr)
    N = (r - 1) // 2
    assert len(X) == N, (p, len(X), N)
    assert len(Xp) == N, (p, len(Xp), N)
    assert x0 not in X, (p, "x0 unexpectedly in X")

    B = p // 4
    img = {}
    seen = set()
    violations = 0
    for x in X:
        d = (x - x0) % p
        assert d != 0
        di = inv(d, p)
        xp = (x + t * di + u * di * di) % p
        if xp in seen:
            violations += 1
        seen.add(xp)
        img[x] = xp
    image_set = seen
    bijection_ok = (len(image_set) == N and image_set == Xp)
    if not bijection_ok:
        violations += 1
    assert violations == 0, (p, "phi_x not a bijection")

    n1 = sum(1 for x in X if x < B)
    n2 = sum(1 for x in Xp if x < B)
    O = sum(1 for x in X if x < B and img[x] < B)
    mu = n1 * n2 / N
    sigma2 = n1 * n2 * (N - n1) * (N - n2) / (N * N * (N - 1))
    sigma = math.sqrt(sigma2)
    z = (O - mu) / sigma

    xs = sorted(X)
    ys = [img[x] for x in xs]
    rho = pearson_exact(xs, ys)
    zcorr = rho * math.sqrt(N - 1)

    return {
        "p": p,
        "b": b,
        "r": r,
        "r_prime": is_prime(r),
        "r_ne_p": r != p,
        "x0": x0,
        "psi3_root_count": len(roots),
        "a_prime": ap,
        "b_prime": bp,
        "N": N,
        "B": B,
        "n1": n1,
        "n2": n2,
        "O_p": O,
        "mu_p": mu,
        "sigma_p": sigma,
        "z_p": z,
        "rho_p": rho,
        "z_corr_p": zcorr,
        "order_E_prime": rp,
        "order_E_prime_equals_r": rp == r,
        "bijection_ok": bijection_ok,
        "violations": violations,
    }


def check_mod3_obstruction_sample():
    """Exhaustively verify the p=2 mod 3 obstruction on p=101."""
    p = 101
    assert p % 3 == 2
    qr = qr_set(p)
    prime_order_with_root = 0
    prime_order_total = 0
    for b in range(1, p):
        if (4 + 27 * b * b) % p == 0:
            continue
        r = curve_order(1, b, p, qr)
        if is_prime(r) and r != p:
            prime_order_total += 1
            if psi3_roots(b, p):
                prime_order_with_root += 1
    assert prime_order_total > 0 and prime_order_with_root == 0
    return {"sample_p": p, "prime_order_b_total": prime_order_total,
            "prime_order_b_with_psi3_root": prime_order_with_root}


def main():
    rows = []
    infeasible = []
    for p in PRIMES:
        if p % 3 == 2:
            # Rigorous structural infeasibility (see module docstring).
            infeasible.append({"p": p, "reason": "p == 2 mod 3 obstruction: psi_3 root forces 3 | r, contradicting prime r > 3"})
            print("p=%d: infeasible (p == 2 mod 3 obstruction)" % p)
            continue
        qr = qr_set(p)
        row = analyze(p, qr)
        rows.append(row)
        print(
            "p=%d b=%d r=%d x0=%d N=%d B=%d n1=%d n2=%d O=%d mu=%.4f sigma=%.4f z=%.6f rho=%.6f zcorr=%.6f"
            % (
                p, row["b"], row["r"], row["x0"], row["N"], row["B"],
                row["n1"], row["n2"], row["O_p"], row["mu_p"],
                row["sigma_p"], row["z_p"], row["rho_p"], row["z_corr_p"],
            )
        )

    sample = check_mod3_obstruction_sample()
    K = len(rows)
    Z = sum(row["z_p"] for row in rows) / math.sqrt(K)
    max_abs_z = max(abs(row["z_p"]) for row in rows)
    max_abs_zcorr = max(abs(row["z_corr_p"]) for row in rows)
    all_ok = all(
        row["r_prime"] and row["r_ne_p"] and row["bijection_ok"]
        and row["order_E_prime_equals_r"] and row["violations"] == 0
        for row in rows
    )
    clause1 = max_abs_z < 3.0
    clause2 = abs(Z) < 2.5
    clause3 = max_abs_zcorr < 3.0
    decorrelation_pass = bool(all_ok and clause1 and clause2 and clause3)
    # The stated hypothesis quantifies over all 6 primes; 2 of the 6 admit no
    # curve satisfying the construction, so the 6-curve claim is infeasible.
    outcome = "inconclusive" if infeasible else ("supports" if decorrelation_pass else "refutes")

    summary = {
        "ok": True,
        "task": "T-10541",
        "feasible_curves": K,
        "infeasible_curves": len(infeasible),
        "all_structural_checks_pass": all_ok,
        "max_abs_z_p": round(max_abs_z, 6),
        "pooled_Z": round(Z, 6),
        "max_abs_z_corr_p": round(max_abs_zcorr, 6),
        "clause1_max_z_lt_3": clause1,
        "clause2_pooled_Z_lt_2_5": clause2,
        "clause3_max_zcorr_lt_3": clause3,
        "decorrelation_clauses_pass_on_feasible": decorrelation_pass,
        "verdict": outcome,
    }
    print("infeasible: " + json.dumps(infeasible, sort_keys=True))
    print("mod3_sample_check: " + json.dumps(sample, sort_keys=True))
    print("per-curve table (JSON): " + json.dumps(rows, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
