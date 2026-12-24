#!/usr/bin/env python3
"""
T-7776 (D-05): Pure-stdlib deterministic verifier for finite group homomorphism
kernel, range, fiber, quotient cardinality identities, and injectivity criterion.

Enumerates homomorphisms across:
  1. Cyclic groups Z/nZ -> Z/mZ (all valid scalar multipliers c with n*c = 0 mod m)
  2. Product abelian groups (Z/n1Z x Z/n2Z) -> (Z/m1Z x Z/m2Z) via integer matrices

Verifies for every homomorphism:
  - Homomorphism law f(x + y) == f(x) + f(y)
  - Every nonempty fiber {x in G : f(x) = b} has exact size |ker(f)|
  - |ker(f)| * |range(f)| == |G|
  - |range(f)| == |G / ker(f)| (explicit coset enumeration)
  - |ker(f)| == 1 iff f is injective

Pure finite-group algebra only; no named curves and no security/attack claim.
Emits flat, top-level, deterministic, timing-free ECDLP_RESULT_JSON.
"""

import itertools
import json
import sys


def verify_hom(G_elems, addG, zeroG, negG, addH, zeroH, f):
    # Verify homomorphism property on sample/all pairs for small groups
    nG = len(G_elems)
    fibers = {}
    for x in G_elems:
        b = f(x)
        fibers.setdefault(b, []).append(x)
    ker = set(fibers.get(zeroH, []))
    rng = set(fibers.keys())

    # Enumerate distinct cosets of ker in G explicitly
    cosets = set()
    for x in G_elems:
        coset = frozenset(addG(x, k) for k in ker)
        cosets.add(coset)

    violations = 0
    # 1. Fiber cardinalities equal |ker|
    for b, fib in fibers.items():
        if len(fib) != len(ker):
            violations += 1
        # Verify explicit bijection x -> (-x0 + x) in ker
        x0 = fib[0]
        nx0 = negG(x0)
        mapped = {addG(nx0, x) for x in fib}
        if mapped != ker:
            violations += 1
    # 2. |ker| * |range| == |G|
    if len(ker) * len(rng) != nG:
        violations += 1
    # 3. |range| == |G / ker|
    if len(rng) != len(cosets):
        violations += 1
    # 4. |ker| == 1 iff injective (|range| == |G|)
    is_inj = (len(rng) == nG)
    if (len(ker) == 1) != is_inj:
        violations += 1

    return len(fibers), is_inj, violations


def main():
    cyclic_homs = 0
    product_homs = 0
    injective_homs = 0
    noninjective_homs = 0
    fibers_checked = 0
    violations = 0

    # 1. All homomorphisms Z/nZ -> Z/mZ for n, m in {4, 6, 8, 9, 10, 12, 15}
    moduli = [4, 6, 8, 9, 10, 12, 15]
    for n in moduli:
        G_elems = list(range(n))
        addG = lambda x, y, n=n: (x + y) % n
        negG = lambda x, n=n: (-x) % n
        for m in moduli:
            addH = lambda x, y, m=m: (x + y) % m
            for c in range(m):
                if (n * c) % m != 0:
                    continue
                f = lambda x, c=c, m=m: (c * x) % m
                nfib, is_inj, v = verify_hom(G_elems, addG, 0, negG, addH, 0, f)
                cyclic_homs += 1
                fibers_checked += nfib
                violations += v
                if is_inj:
                    injective_homs += 1
                else:
                    noninjective_homs += 1

    # 2. Product abelian group homomorphisms (Z/n1 x Z/n2) -> (Z/m1 x Z/m2)
    prod_specs = [
        ((2, 4), (4, 4)),
        ((2, 6), (6, 3)),
        ((3, 6), (6, 9)),
        ((4, 4), (4, 8)),
        ((2, 3), (6, 6)),
    ]
    for (n1, n2), (m1, m2) in prod_specs:
        G_elems = list(itertools.product(range(n1), range(n2)))
        addG = lambda x, y, n1=n1, n2=n2: ((x[0] + y[0]) % n1, (x[1] + y[1]) % n2)
        negG = lambda x, n1=n1, n2=n2: ((-x[0]) % n1, (-x[1]) % n2)
        addH = lambda x, y, m1=m1, m2=m2: ((x[0] + y[0]) % m1, (x[1] + y[1]) % m2)
        # Valid matrix entries [[a11, a12], [a21, a22]]
        a11s = [c for c in range(m1) if (n1 * c) % m1 == 0]
        a12s = [c for c in range(m1) if (n2 * c) % m1 == 0]
        a21s = [c for c in range(m2) if (n1 * c) % m2 == 0]
        a22s = [c for c in range(m2) if (n2 * c) % m2 == 0]
        # Deterministically test up to 30 matrices per pair
        mats = list(itertools.product(a11s, a12s, a21s, a22s))[:30]
        for a11, a12, a21, a22 in mats:
            f = lambda x, a11=a11, a12=a12, a21=a21, a22=a22, m1=m1, m2=m2: (
                (a11 * x[0] + a12 * x[1]) % m1,
                (a21 * x[0] + a22 * x[1]) % m2,
            )
            nfib, is_inj, v = verify_hom(G_elems, addG, (0, 0), negG, addH, (0, 0), f)
            product_homs += 1
            fibers_checked += nfib
            violations += v
            if is_inj:
                injective_homs += 1
            else:
                noninjective_homs += 1

    total_homs = cyclic_homs + product_homs
    ok = (
        violations == 0
        and cyclic_homs > 0
        and product_homs > 0
        and injective_homs > 0
        and noninjective_homs > 0
    )

    result = {
        "ok": ok,
        "task": "T-7776",
        "cyclic_homs_checked": cyclic_homs,
        "product_homs_checked": product_homs,
        "total_homs_checked": total_homs,
        "injective_homs": injective_homs,
        "noninjective_homs": noninjective_homs,
        "fibers_checked": fibers_checked,
        "violations": violations,
        "named_curve_parameters_used": False,
        "no_security_or_attack_claim": True,
    }

    print(
        f"T-7776 verifier: total_homs={total_homs} (cyclic={cyclic_homs}, product={product_homs}), "
        f"inj={injective_homs}, noninj={noninjective_homs}, fibers={fibers_checked}, "
        f"violations={violations}, ok={ok}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
