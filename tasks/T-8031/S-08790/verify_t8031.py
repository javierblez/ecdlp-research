#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8031 (Tonelli-Shanks & p=5 mod8).

Checks on synthetic small primes:
  1. Tonelli-Shanks initialization invariant, step invariant and termination
     soundness for square roots in F_p.
  2. p = 5 mod 8 positive branch: if a^(2m+1)=1 then (a^(m+1))^2=a,
     and integer divisibility p | (a^(2m+1)-1) -> p | ((a^(m+1))^2-a).
  3. p = 5 mod 8 negative branch: i=2^(2m+1) satisfies i^2=-1 and if
     a^(2m+1)=-1 then (a^(m+1)*i)^2=a.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    violations = 0
    ts_primes = [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113]
    ts_init_checks = ts_step_checks = ts_term_checks = 0
    pos_branch_checks = neg_branch_checks = neg_minus_one_checks = 0
    for p in ts_primes:
        # Factor p-1 = q * 2^s
        q = p - 1
        s = 0
        while q % 2 == 0:
            q //= 2
            s += 1
        if s == 0:
            continue
        # Find non-residue z
        z = 2
        while pow(z, (p - 1) // 2, p) != p - 1:
            z += 1
        for a in range(1, p):
            if pow(a, (p - 1) // 2, p) != 1:
                continue
            # Init invariant
            c = pow(z, q, p)
            x = pow(a, (q + 1) // 2, p)
            t = pow(a, q, p)
            m = s
            init_ok = (x * x - t * a) % p == 0
            if m >= 1:
                init_ok = init_ok and pow(t, 1 << (m - 1), p) == 1
                init_ok = init_ok and pow(c, 1 << (m - 1), p) == p - 1
            if init_ok:
                ts_init_checks += 1
            else:
                violations += 1
            # TS loop
            ok = True
            while t != 1:
                if m <= 1:
                    ok = False
                    break
                # least i in [1, m-1] with t^(2^i)=1
                i = 1
                tpow = (t * t) % p
                while i < m - 1 and tpow != 1:
                    tpow = (tpow * tpow) % p
                    i += 1
                if tpow != 1 or i >= m:
                    ok = False
                    break
                # t^(2^(i-1)) should be -1
                if pow(t, 1 << (i - 1), p) != p - 1:
                    ok = False
                    break
                b = pow(c, 1 << (m - i - 1), p)
                x = (x * b) % p
                t = (t * b * b) % p
                c = (b * b) % p
                m = i
                # check invariants
                inv = (x * x - t * a) % p == 0
                inv = inv and pow(t, 1 << (m - 1), p) == 1
                inv = inv and pow(c, 1 << (m - 1), p) == p - 1
                if inv:
                    ts_step_checks += 1
                else:
                    violations += 1
                    ok = False
                    break
            if ok and (x * x) % p == a:
                ts_term_checks += 1
            else:
                violations += 1

        if p % 8 == 5:
            m = (p - 5) // 8
            i_sqrt = pow(2, 2 * m + 1, p)
            if (i_sqrt * i_sqrt) % p == p - 1:
                neg_minus_one_checks += 1
            else:
                violations += 1
            for a in range(p):
                if pow(a, 2 * m + 1, p) == 1:
                    if pow(a, m + 1, p) ** 2 % p == a:
                        pos_branch_checks += 1
                    else:
                        violations += 1
                    # integer divisibility positive branch
                    if (a ** (2 * m + 1) - 1) % p == 0:
                        if ((a ** (m + 1)) ** 2 - a) % p != 0:
                            violations += 1
                if pow(a, 2 * m + 1, p) == p - 1:
                    if pow((pow(a, m + 1, p) * i_sqrt) % p, 2, p) == a:
                        neg_branch_checks += 1
                    else:
                        violations += 1

    out = {
        "task": "T-8031",
        "ok": violations == 0 and ts_init_checks > 0 and ts_term_checks > 0,
        "violations": violations,
        "primes_checked": len(ts_primes),
        "ts_init_invariant_checks": ts_init_checks,
        "ts_step_invariant_checks": ts_step_checks,
        "ts_termination_checks": ts_term_checks,
        "p5mod8_positive_branch_checks": pos_branch_checks,
        "p5mod8_negative_branch_checks": neg_branch_checks,
        "p5mod8_sqrt_minus_one_checks": neg_minus_one_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8031 Tonelli-Shanks and p=5 mod 8 verifier: synthetic small primes only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
