#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for the proposed dual-number algebra
formalization: dual ring laws and power rule over small prime fields.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves or
ECDLP complexity/security claim.
"""
import hashlib
import json

PRIMES = (1009, 10007, 1000003)
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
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
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def dual_mul(p, q, mod):
    a, b = p
    c, d = q
    return ((a * c) % mod, (a * d + b * c) % mod)


def dual_pow(p, n, mod):
    acc = (1, 0)
    base = p
    while n > 0:
        if n & 1:
            acc = dual_mul(acc, base, mod)
        base = dual_mul(base, base, mod)
        n >>= 1
    return acc


def det_val(label, mod):
    return int.from_bytes(hashlib.sha256(label.encode("ascii")).digest(), "big") % mod


def main():
    violations = 0
    total = 0
    ring_ok = 0
    power_ok = 0
    poly_ok = 0
    for pidx, prime in enumerate(PRIMES):
        if not is_probable_prime(prime):
            violations += 1
        for idx in range(20):
            total += 1
            a = det_val(f"dual:{pidx}:{idx}:a", prime)
            b = det_val(f"dual:{pidx}:{idx}:b", prime)
            c = det_val(f"dual:{pidx}:{idx}:c", prime)
            d = det_val(f"dual:{pidx}:{idx}:d", prime)
            e = det_val(f"dual:{pidx}:{idx}:e", prime)
            f = det_val(f"dual:{pidx}:{idx}:f", prime)
            one = (1, 0)
            P = (a, b)
            Q = (c, d)
            R = (e, f)
            laws_ok = (
                dual_mul(P, one, prime) == P
                and dual_mul(one, P, prime) == P
                and dual_mul(P, Q, prime) == dual_mul(Q, P, prime)
                and dual_mul(dual_mul(P, Q, prime), R, prime)
                == dual_mul(P, dual_mul(Q, R, prime), prime)
            )
            if laws_ok:
                ring_ok += 1
            else:
                violations += 1
            # Power rule (a+b ey)^n = a^n + n a^(n-1) b ey.
            pow_good = True
            for n in range(0, 11):
                got = dual_pow(P, n, prime)
                if n == 0:
                    expected = (1, 0)
                else:
                    expected = (
                        pow(a, n, prime),
                        (n * pow(a, n - 1, prime) * b) % prime,
                    )
                if got != expected:
                    pow_good = False
                    break
            if pow_good:
                power_ok += 1
            else:
                violations += 1
            # Evaluate p(a + ey) for degree-5 polynomial; second component
            # must equal formal derivative p'(a).
            coeffs = [
                det_val(f"dual:{pidx}:{idx}:coef:{k}", prime) for k in range(1, 6)
            ]
            # p(x) = c1*x + c2*x^2 + ... + c5*x^5 (constant c0 omitted)
            val = (0, 0)
            deriv = 0
            for k, ck in enumerate(coeffs, start=1):
                term = dual_pow(P, k, prime)
                val = (
                    (val[0] + ck * term[0]) % prime,
                    (val[1] + ck * term[1]) % prime,
                )
                deriv = (deriv + ck * k * pow(a, k - 1, prime)) % prime
            if val[1] == (b * deriv) % prime:
                poly_ok += 1
            else:
                violations += 1

    out = {
        "proposal": "dual_numbers",
        "purpose": "pre-proposal standalone Lean/verifier preflight",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "cases_tested": total,
        "ring_law_cases_ok": ring_ok,
        "power_rule_cases_ok": power_ok,
        "polynomial_derivative_cases_ok": poly_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and ring_ok == total
            and power_ok == total
            and poly_ok == total
        ),
    }
    print("Dual-number proposal preflight verifier over small prime fields.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
