#!/usr/bin/env python3
"""Deterministic verifier for T-10699 (division-preimage quotient eigenvalue).

Pure-stdlib finite-group audit of the abstract argument over
G = Z/r x Z/l (r,l distinct primes). A hom pi fixing P0=(1,0) is determined by
pi(T) = b*T for T=(0,1) with b in Z/l; pi(x,y)=(x, b*y). Checks:
  * for odd prime r and any prime l != r, for every b in Z/l, the sign
    alternative pi(P0+T)=-(P0+T) cannot hold (the algebraic contradiction);
  * for the exceptional r=2, b=-1 mod l satisfies the sign alternative,
    verifying that r != 2 is a necessary hypothesis;
  * fixed points pi(P0+T)=P0+T always force pi(T)=T.
The universal Lean proof is Main.lean.
"""
import json


def primes_upto(n):
    out = []
    for x in range(2, n + 1):
        if all(x % d for d in range(2, int(x ** 0.5) + 1)):
            out.append(x)
    return out


def add_mod(a, b, mod):
    return tuple((x + y) % m for x, y, m in zip(a, b, mod))


def neg_mod(a, mod):
    return tuple((-x) % m for x, m in zip(a, mod))


def scale_mod(k, a, mod):
    return tuple((k * x) % m for x, m in zip(a, mod))


def main():
    ps = [p for p in primes_upto(29)]
    odd_pairs = 0
    odd_no_sign = 0
    eig_ok = 0
    eig_cases = 0
    r2_counterexamples = 0
    for r in ps:
        for l in ps:
            if r == l:
                continue
            mod = (r, l)
            P0 = (1 % r, 0)
            T = (0, 1 % l)
            for b in range(l):
                def pi(x, mod=mod, b=b):
                    return ((x[0]) % mod[0], (b * x[1]) % mod[1])
                # Additivity sanity checks on representative pairs.
                for u, v in [(P0, T), (T, T), (P0, P0), (P0, (0, 2 % l))]:
                    assert pi(add_mod(u, v, mod)) == add_mod(
                        pi(u), pi(v), mod)
                assert pi(P0) == P0
                P0T = add_mod(P0, T, mod)
                sign = pi(P0T) == neg_mod(P0T, mod)
                fixed = pi(P0T) == P0T
                if fixed:
                    eig_cases += 1
                    if pi(T) == T:
                        eig_ok += 1
                if r % 2 == 1:
                    odd_pairs += 1
                    if not sign:
                        odd_no_sign += 1
                else:
                    if sign:
                        r2_counterexamples += 1
    summary = {
        "ok": (odd_pairs == odd_no_sign and eig_cases == eig_ok
               and r2_counterexamples > 0),
        "prime_count": len(ps),
        "odd_r_test_cases": odd_pairs,
        "odd_r_sign_impossible_cases": odd_no_sign,
        "eigenvalue_one_cases": eig_cases,
        "eigenvalue_one_passed": eig_ok,
        "r_equals_2_sign_counterexamples": r2_counterexamples,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
