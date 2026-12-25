#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8500 (ECDLP.R408J0.H1):
ramified Eisenstein sqrt(-3) algebra and Velu 3-isogeny E_b -> E_{-27b}.

For every p in {1009, 2029, 4099}, b in {1, 4, 7}, deterministic minimal
nontrivial beta with beta^2+beta+1=0 mod p, and s=2*beta+1 mod p:
  - verifies s^2=-3, s^6=-27, s=(1-beta)*beta, (1-beta)*(1-beta^2)=3;
  - enumerates all affine points of E_b: y^2=x^3+b over F_p;
  - for 100% of points with x != 0 verifies the cleared identity
      (y*(x^3-8b))^2 = (x^3+4b)^3 - 27*b*x^6  (mod p)
    and the divided Velu 3-isogeny image
      X=(x^3+4b)/x^2, Y=y*(x^3-8b)/x^3
    lies on E_{-27b}: Y^2 = X^3 - 27*b (mod p).

Emits compact flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only;
no ECDLP complexity or cryptographic security claim.
"""
import json

PRIMES = (1009, 2029, 4099)
B_VALUES = (1, 4, 7)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def enumerate_affine_points(b, p):
    pts = []
    for x in range(p):
        y = sqrt_mod(pow(x, 3, p) + b, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def main():
    violations = 0
    out = {
        "task_id": "T-8500",
        "theorem": "ECDLP.R408J0.H1",
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_p_ok = True
    all_s_identities_ok = True
    all_cleared_ok = True
    all_mapped_on_codomain_ok = True
    total_affine = 0
    total_x_nonzero = 0
    total_cleared_ok = 0
    total_mapped_ok = 0
    total_x_zero_skipped = 0

    for p in PRIMES:
        p_ok = is_prime(p) and p % 3 == 1
        if not p_ok:
            all_p_ok = False
            violations += 1
        beta = next(x for x in range(2, p) if (x * x + x + 1) % p == 0)
        s = (2 * beta + 1) % p
        s_identities_ok = (
            (beta * beta + beta + 1) % p == 0
            and (s * s) % p == (-3) % p
            and pow(s, 6, p) == (-27) % p
            and s == (1 - beta) * beta % p
            and (1 - beta) * (1 - beta * beta) % p == 3
        )
        if not (p_ok and s_identities_ok):
            all_s_identities_ok = False
            violations += 1
        for b in B_VALUES:
            pts = enumerate_affine_points(b, p)
            total_affine += len(pts)
            x_nonzero = 0
            x_zero = 0
            cleared_ok = 0
            mapped_ok = 0
            for x, y in pts:
                if x % p == 0:
                    x_zero += 1
                    total_x_zero_skipped += 1
                    continue
                x_nonzero += 1
                total_x_nonzero += 1
                x2 = x * x % p
                x3 = x2 * x % p
                lhs = pow((y * (x3 - 8 * b)) % p, 2, p)
                rhs = (pow((x3 + 4 * b) % p, 3, p) - 27 * b * pow(x, 6, p)) % p
                if lhs == rhs:
                    cleared_ok += 1
                    total_cleared_ok += 1
                else:
                    all_cleared_ok = False
                    violations += 1
                X = (x3 + 4 * b) % p * pow(x2, -1, p) % p
                Y = y * (x3 - 8 * b) % p * pow(x3, -1, p) % p
                if (Y * Y - (pow(X, 3, p) - 27 * b)) % p == 0:
                    mapped_ok += 1
                    total_mapped_ok += 1
                else:
                    all_mapped_on_codomain_ok = False
                    violations += 1
            prefix = f"p{p}_b{b}"
            out[f"{prefix}_p_prime_ok"] = p_ok
            out[f"{prefix}_beta"] = beta
            out[f"{prefix}_s"] = s
            out[f"{prefix}_s_identities_ok"] = s_identities_ok
            out[f"{prefix}_affine_total"] = len(pts)
            out[f"{prefix}_x_zero_skipped"] = x_zero
            out[f"{prefix}_x_nonzero"] = x_nonzero
            out[f"{prefix}_cleared_identity_ok"] = cleared_ok
            out[f"{prefix}_mapped_on_E_minus27b_ok"] = mapped_ok

    out["all_primes_and_s_identities_ok"] = all_p_ok and all_s_identities_ok
    out["all_cleared_identities_ok"] = all_cleared_ok
    out["all_mapped_points_on_codomain_ok"] = all_mapped_on_codomain_ok
    out["total_affine_points"] = total_affine
    out["total_x_nonzero_points"] = total_x_nonzero
    out["total_x_zero_points_skipped"] = total_x_zero_skipped
    out["total_cleared_identities_ok"] = total_cleared_ok
    out["total_mapped_points_ok"] = total_mapped_ok
    out["ok"] = (
        violations == 0
        and all_s_identities_ok
        and all_cleared_ok
        and all_mapped_on_codomain_ok
        and total_cleared_ok == total_x_nonzero
        and total_mapped_ok == total_x_nonzero
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8500 ramified Eisenstein algebra + Velu 3-isogeny verifier.")
    print(f"x!=0 points={total_x_nonzero}, cleared={total_cleared_ok}, mapped={total_mapped_ok}, violations={violations}")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
