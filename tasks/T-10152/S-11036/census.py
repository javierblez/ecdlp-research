#!/usr/bin/env python3
"""ECDLP T-10152: boundary-regime census for twist DLP independence.

Arithmetic criterion verified (prime r | #E(F_p) = p+1-t, twist E': #E' = p+1+t):
  r | #E'(F_p)  <=>  r | (p+1+t)  <=>  r | 2*t        (p+1 ≡ t mod r)
                <=>  (r = 2 or r | t)                 (r prime)
  Equivalently: r | 2*(p+1) <=> r | 2*t.

Boundary regimes:
  A) t = 0 (supersingular): #E = #E' = p+1, Hom_Fp(E,E') != 0 (Tate/isogenous).
  B) t != 0, r | t, r odd: both carry rational order-r subgroups, p ≡ -1 mod r,
     embedding degree k = 2, NOT Fp-isogenous -> no isogeny transfer between the
     order-r subgroups.
  C) r = 2: r | 2*t trivially; boundary of the odd-prime dichotomy.
  D) t != 0, r ∤ t: r ∤ #E', twist has no order-r subgroup.

Curve-level claim "non-zero homomorphisms exist iff r | #E'(F_p)" is FALSE:
  Hom_Fp(E,E') != 0 iff t = 0 (Tate), whereas r | #E' iff r = 2 or r | t.
  Regime B is a counterexample: r | #E' but t != 0 so Hom_Fp(E,E') = 0.
"""
import json
from sympy import primerange


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(a, b, p):
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def prime_divisors(n):
    n = abs(n)
    out = []
    q = 2
    while q * q <= n:
        if n % q == 0:
            out.append(q)
            while n % q == 0:
                n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        out.append(n)
    return out


def main():
    results = {
        "checked_pairs": 0,
        "criterion_ok": True,
        "regimes": {"A_t0": 0, "B_rt": 0, "C_r2": 0, "D_rnotdiv": 0},
        "boundary_examples": [],
        "hom_counterexamples": [],
    }
    for p in primerange(5, 250):
        curves = []
        a = 1
        while len(curves) < 4 and a < 8:
            b = 1
            while len(curves) < 4 and b < 8:
                if (4 * a * a * a + 27 * b * b) % p != 0:
                    curves.append((a, b))
                b += 1
            a += 1
        for (a, b) in curves:
            N = count_points(a, b, p)
            t = p + 1 - N
            Np = 2 * (p + 1) - N  # #E' = p+1+t
            for r in prime_divisors(N):
                results["checked_pairs"] += 1
                cond_twist = Np % r == 0
                cond_2t = (2 * t) % r == 0
                cond_r2_or_rt = (r == 2) or (t % r == 0)
                cond_2p1 = (2 * (p + 1)) % r == 0
                ok = cond_twist == cond_2t == cond_r2_or_rt == cond_2p1
                if not ok:
                    results["criterion_ok"] = False
                if t == 0:
                    results["regimes"]["A_t0"] += 1
                    results["boundary_examples"].append({
                        "p": p, "a": a, "b": b, "t": t, "N": N, "r": r,
                        "regime": "A_supersingular_t0", "Np": Np,
                        "r_divides_Np": cond_twist,
                    })
                elif r != 2 and t % r == 0:
                    results["regimes"]["B_rt"] += 1
                    results["boundary_examples"].append({
                        "p": p, "a": a, "b": b, "t": t, "N": N, "r": r,
                        "regime": "B_rt_odd_order_r_subgroups", "Np": Np,
                        "r_divides_Np": cond_twist, "p_mod_r": p % r,
                    })
                elif r == 2:
                    results["regimes"]["C_r2"] += 1
                else:
                    results["regimes"]["D_rnotdiv"] += 1
                if r != 2 and t % r == 0 and t != 0:
                    results["hom_counterexamples"].append({
                        "p": p, "a": a, "b": b, "t": t, "N": N, "r": r,
                        "Np": Np,
                    })
    results["boundary_examples"] = results["boundary_examples"][:25]
    results["hom_counterexamples"] = results["hom_counterexamples"][:10]
    print(json.dumps(results))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": results["criterion_ok"]}))


if __name__ == "__main__":
    main()
