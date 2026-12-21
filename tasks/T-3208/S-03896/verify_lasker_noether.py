#!/usr/bin/env python3
"""Independent verification for LaskerNoetherPrimary.lean (Lasker-Noether Primary Decomposition 1905/1921)."""

import json
import math
import pathlib
import re

WORK = pathlib.Path(__file__).resolve().parent
LEAN = WORK / "LaskerNoetherPrimary.lean"
src = LEAN.read_text(encoding="utf-8")

REQUIRED_THMS = [
    "acc_iff_maxCondition",
    "isPrime_radIdeal_of_isPrimary",
    "isPrimary_of_radIdeal_maximal",
    "isPrimary_inf_of_same_radIdeal",
    "radIdeal_colonIdeal_of_isPrimary",
    "prime_avoidance",
    "exists_irreducible_decomp_noetherian",
    "isPrimary_of_isIrreducible_noetherian",
    "exists_minimal_primary_decomp",
    "first_uniqueness_associated_primes",
    "associated_primes_unique",
    "second_uniqueness_isolated_component",
    "isolated_primary_component_unique",
]

clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--.*", "", clean)
has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
has_axiom = bool(re.search(r"^\s*axiom\b", clean, flags=re.M))
present = [t for t in REQUIRED_THMS if re.search(rf"\b(theorem|lemma)\s+{t}\b", clean)]


# 1. Verify primary decomposition & First/Second Uniqueness in Z / nZ and Z:
#    For I = (360) in Z: 360 = 2^3 * 3^2 * 5 => minimal primary decomp {(8), (9), (5)},
#    associated primes {(2), (3), (5)} = {sqrt((360 : x)) prime}.
#    Check every prime (p) via colon (360 : 360/p) = (p) and isolated saturation sat((360), (p)) = (p^e).
def prime_factors(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


n_test = 360
pf = prime_factors(n_test)  # {2: 3, 3: 2, 5: 1}
# Check radical of colon ideal (n : x) in Z = rad(n / gcd(n, x))
colon_rad_primes = set()
for x in range(1, n_test):
    q = n_test // math.gcd(n_test, x)
    qpf = prime_factors(q)
    if len(qpf) == 1:
        colon_rad_primes.add(next(iter(qpf.keys())))

# Check isolated saturation: a in sat((n), (p)) iff exists s coprime to p with n | s*a iff p^e | a
sat_ok = True
for p, e in pf.items():
    pe = p ** e
    for a in range(n_test):
        in_pe = (a % pe == 0)
        # s = n / pe is coprime to p
        s_wit = n_test // pe
        in_sat = ((s_wit * a) % n_test == 0) and (s_wit % p != 0)
        if in_pe != in_sat:
            sat_ok = False

# 2. Classic non-unique embedded component example in k[x, y]:
#    I = (x^2, x*y) has TWO distinct minimal primary decompositions:
#      D1 = {(x), (x^2, y)}   and   D2 = {(x), (x^2, x*y, y^2)}
#    Both have the EXACT SAME associated primes {(x), (x, y)} (First Uniqueness),
#    and the EXACT SAME isolated component (x) (Second Uniqueness),
#    while the embedded component for (x, y) is non-unique!
#    Verify on monomials x^i y^j with i + j <= 4:
monoms = [(i, j) for i in range(5) for j in range(5) if i + j <= 4]
in_I = {(i, j) for (i, j) in monoms if i >= 2 or (i >= 1 and j >= 1)}
in_Q_iso = {(i, j) for (i, j) in monoms if i >= 1}  # (x)
in_Q_emb1 = {(i, j) for (i, j) in monoms if i >= 2 or j >= 1}  # (x^2, y)
in_Q_emb2 = {(i, j) for (i, j) in monoms if i + j >= 2}  # (x^2, xy, y^2)
decomp1_ok = (in_Q_iso & in_Q_emb1) == in_I
decomp2_ok = (in_Q_iso & in_Q_emb2) == in_I
emb_distinct = in_Q_emb1 != in_Q_emb2
# Saturation of I at minimal prime (x): monomials (i, j) with y^k * x^i y^j in I for some k >= 0 (since y notin (x))
sat_xy_iso = {(i, j) for (i, j) in monoms if any((i, j + k) in in_I for k in range(3))}
iso_sat_ok = sat_xy_iso == in_Q_iso

all_ok = (
    not has_sorry
    and not has_axiom
    and len(present) == len(REQUIRED_THMS)
    and colon_rad_primes == set(pf.keys())
    and sat_ok
    and decomp1_ok
    and decomp2_ok
    and emb_distinct
    and iso_sat_ok
)

print(
    json.dumps(
        {
            "file": LEAN.name,
            "bytes": len(src.encode("utf-8")),
            "theorems_checked": len(present),
            "theorems_required": len(REQUIRED_THMS),
            "no_sorry_or_axiom": (not has_sorry and not has_axiom),
            "z360_assoc_primes": sorted(colon_rad_primes),
            "z360_sat_ok": sat_ok,
            "kxy_two_minimal_decomps_ok": (decomp1_ok and decomp2_ok and emb_distinct),
            "kxy_isolated_sat_ok": iso_sat_ok,
            "all_checks_pass": all_ok,
        }
    )
)
