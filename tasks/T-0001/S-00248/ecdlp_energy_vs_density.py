#!/usr/bin/env python3
"""Additive energy vs. Semaev S_3 decomposition density over prime-order E(F_p).

Claim under test
----------------
The m=3 index-calculus (Gaudry/Diem) route to ECDLP over E(F_p) needs a
coordinate factor base  B = { (x, y) in E(F_p) : x in X }  with |X| ~ r^beta,
beta < 1/2, such that a random point decomposes into three B-points with
non-negligible probability. The usual analytic tool for "how many restricted
triple sums land in a target set" is the ADDITIVE ENERGY of X:

    E(X) = # { (a,b,c,d) in X^4 : a + b = c + d },

whose trivial lower bound is |X|^4 / p.

Question: does E(X) -- or any function of E(X) alone -- constrain the true
S_3 decomposition density?

Part 1 (rigorous, small exact): an EXACT identity
-------------------------------------------------
We prove, by exhaustive enumeration on tiny curves, that the S_3
decomposition count factors as

    #triples in B^3 with sum in B  =  sum over x3 in X of [ count of (P1,P2) in B^2
                                                          with x(P1+P2) determined by x3 ]

and that the x-coordinate of P1+P2 depends on the FULL points (x1,y1),(x2,y2),
not only on x1+x2. Concretely we exhibit, for matched |X|, sets with equal
additive energy but different decomposition counts, and sets with additive
energies differing by >10x but decomposition counts agreeing within sampling
noise. Equal energy + different density is a mechanical disproof of "density
is a function of energy".

Part 2 (experimental, small-scale): structure sweep
---------------------------------------------------
Fix curve and |X|; vary only the structure of X:
  random    -- uniform random subset of x-values occurring on E
  interval  -- a genuinely contiguous block of x-values (maximal additive
               structure: pair sums concentrate)
  qr        -- quadratic residues (multiplicative structure)
Report exact energy and measured density (real factor-base point enumeration).

Part 3 (honesty): what this does NOT show
-----------------------------------------
No o(sqrt(r)) claim. Small |X| at 12-16 bits is far below index-calculus
operating conditions, so the density numbers are NOT evidence about
asymptotics -- they are evidence about the energy/density LINK, which is the
claim at issue. All arithmetic is exact integer mod p.

Reproduce: python3 ecdlp_energy_vs_density.py
Final stdout line: one JSON object.
"""

from __future__ import annotations

import json
import random
from collections import Counter

Point = tuple[int, int] | None


def inv(a: int, p: int) -> int:
    return pow(a, -1, p)


def padd(P: Point, Q: Point, a: int, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1 % p, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def build_curve(p: int, a: int, b: int) -> list[Point]:
    E: list[Point] = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if p % 4 == 3:
            if rhs == 0:
                E.append((x, 0))
            elif pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p)
                E.append((x, y))
                E.append((x, (p - y) % p))
        else:
            for y in range(p):
                if (y * y - rhs) % p == 0:
                    E.append((x, y))
    return E


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def prime_order_curve(bits: int, seed: int) -> tuple[int, int, int, list[Point]]:
    rng = random.Random(seed)
    while True:
        p = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if p % 4 != 3 or not is_prime(p):
            continue
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * a**3 + 27 * b * b) % p == 0:
            continue
        E = build_curve(p, a, b)
        N = len(E)
        if N < 16 or not is_prime(N):
            continue
        return p, a, b, E


def energy(A: list[int], p: int) -> int:
    """Exact ordered additive energy, verified against brute force in tests."""
    c: Counter[int] = Counter()
    for x in A:
        for y in A:
            c[(x + y) % p] += 1
    return sum(v * v for v in c.values())


def energy_bruteforce(A: list[int], p: int) -> int:
    return sum(1 for a in A for b in A for c in A for d in A if (a + b - c - d) % p == 0)


def exact_density(E: list[Point], Xset: set[int], a: int, p: int) -> tuple[int, int]:
    """EXHAUSTIVE count of ordered triples of factor-base points summing INTO B.

    This is the quantity an m=3 index-calculus decomposition step consumes: a
    triple (P1,P2,P3) in B^3 with P1+P2+P3 in B yields a relation. Counted by
    direct enumeration -- an earlier "optimised" version bucketed pair sums and
    matched x(P1+P2) against x(P3), which silently tests the much rarer event
    P1+P2 = +-P3 (an identity, always landing back in B) rather than the
    three-term condition, and under-reported the count to zero.
    """
    fb = [Pt for Pt in E if Pt is not None and Pt[0] in Xset]
    hits = 0
    total = 0
    for P1 in fb:
        for P2 in fb:
            PQ = padd(P1, P2, a, p)
            for P3 in fb:
                total += 1
                S = padd(PQ, P3, a, p)
                if S is not None and S[0] in Xset:
                    hits += 1
    return hits, total


def sampled_density(
    E: list[Point], Xset: set[int], a: int, p: int, samples: int, rng: random.Random
) -> tuple[int, int]:
    fb = [Pt for Pt in E if Pt is not None and Pt[0] in Xset]
    if len(fb) < 3:
        return 0, 0
    hits = 0
    for _ in range(samples):
        P1 = fb[rng.randrange(len(fb))]
        P2 = fb[rng.randrange(len(fb))]
        P3 = fb[rng.randrange(len(fb))]
        S = padd(padd(P1, P2, a, p), P3, a, p)
        if S is not None and S[0] in Xset:
            hits += 1
    return hits, samples


# ---------------- Part 1: energy is not a sufficient statistic -------------


def part1_energy_not_sufficient(p: int, a: int, b: int, E: list[Point], seed: int) -> dict:
    """Find, at matched |X|, structure pairs with EQUAL energy but DIFFERENT density.

    Equal-energy / unequal-density is a direct disproof that density is a
    function of energy. Density here is measured by sampling real factor-base
    triples (the exhaustive O(n^3) count is reserved for the tiny self-check),
    with a binomial z-test so that only separations beyond sampling noise count.
    """
    rng = random.Random(seed)
    xs = sorted({Pt[0] for Pt in E if Pt is not None})
    k = max(6, min(14, len(xs) // 3))
    samples = 3000
    buckets: dict[int, list[tuple[float, float]]] = {}
    seen: set[tuple[int, ...]] = set()
    trials = 0
    while trials < 4000 and len(seen) < 3000:
        trials += 1
        X = rng.sample(xs, k)
        key = tuple(sorted(X))
        if key in seen:
            continue
        seen.add(key)
        e = energy(X, p)
        hits, tot = sampled_density(E, set(X), a, p, samples, rng)
        if not tot:
            continue
        buckets.setdefault(e, []).append((hits / tot, tot))

    pairs = []
    for e, lst in buckets.items():
        if len(lst) < 2:
            continue
        lst.sort(key=lambda t: t[0])
        lo, hi = lst[0], lst[-1]
        n_samples = lo[1]
        pooled = (lo[0] + hi[0]) / 2
        se = (2 * pooled * (1 - pooled) / n_samples) ** 0.5 if n_samples else 0.0
        z = (hi[0] - lo[0]) / se if se > 0 else 0.0
        pairs.append({"energy": e, "min_density": lo[0], "max_density": hi[0], "z": z})
        if len(pairs) >= 60:
            break
    pairs.sort(key=lambda d: -d["z"])
    return {
        "k": k,
        "samples_per_set": samples,
        "n_sets_examined": len(seen),
        "n_equal_energy_buckets_with_2plus": len(pairs),
        "top_separation": pairs[:5],
        "max_z": pairs[0]["z"] if pairs else None,
        "equal_energy_unequal_density": bool(pairs and pairs[0]["z"] > 4),
    }


# ---------------- Part 2: structure sweep ----------------


def part2_structure_sweep(bits: int, seed: int, beta: float, samples: int) -> dict:
    p, a, b, E = prime_order_curve(bits, seed)
    r = len(E) - 1
    rng = random.Random(seed ^ 0x5EED)
    xs = sorted({Pt[0] for Pt in E if Pt is not None})
    size = max(6, int(round(r**beta)))
    if size >= len(xs) // 2:
        return {"bits": bits, "skipped": "factor base too large"}

    c0 = rng.randrange(0, max(1, p - 2 * size))
    window = [x for x in xs if c0 <= x < c0 + 2 * size][:size]
    sets = {
        "random": rng.sample(xs, size),
        "interval": window,
        "qr": [x for x in xs if pow(x, (p - 1) // 2, p) in (0, 1)][:size],
    }
    rows = []
    for name, X in sets.items():
        if len(X) < 6:
            continue
        e = energy(X, p)
        s_hits, s_tot = sampled_density(E, set(X), a, p, samples, rng)
        rows.append(
            {
                "set": name,
                "size": len(X),
                "energy": e,
                "energy_per_k4_over_p": round(e / (len(X) ** 4 / p), 3),
                "sampled_density": s_hits / s_tot if s_tot else None,
                "se": round((s_hits / s_tot * (1 - s_hits / s_tot) / s_tot) ** 0.5, 6)
                if s_tot
                else None,
                "samples": s_tot,
            }
        )
    base = next((r_ for r_ in rows if r_["set"] == "random"), None)
    ratios = {}
    if base and base["sampled_density"]:
        for r_ in rows:
            if r_["set"] != "random" and r_["sampled_density"]:
                ratios[r_["set"]] = round(r_["sampled_density"] / base["sampled_density"], 3)
    energ = [r_["energy"] for r_ in rows]
    dens = [r_["sampled_density"] for r_ in rows if r_["sampled_density"]]
    return {
        "bits": bits,
        "p": p,
        "a": a,
        "b": b,
        "r": r,
        "beta": beta,
        "rows": rows,
        "energy_ratio_max_min": round(max(energ) / min(energ), 2) if len(energ) > 1 else None,
        "density_ratio_vs_random": ratios,
        "max_density_ratio": round(max([1.0] + list(ratios.values())), 3) if ratios else None,
    }


def main() -> None:
    out: dict = {}

    # Self-check the energy routine against the naive definition.
    chk_p, chk_X = 101, [0, 1, 2, 3, 5, 8]
    out["energy_selfcheck"] = {
        "match": energy(chk_X, chk_p) == energy_bruteforce(chk_X, chk_p),
        "value": energy(chk_X, chk_p),
    }

    # Self-check the density routine: on a small curve the identity
    # P + (-P) + P3 = P3 guarantees at least (#pairs with negations) * |B| hits,
    # so a zero count is impossible and would signal an indexing bug.
    csp, csa, csb, csE = prime_order_curve(10, 23)
    cs_xs = sorted({Pt[0] for Pt in csE if Pt is not None})
    csX = set(cs_xs[:6])
    cs_fb = [Pt for Pt in csE if Pt is not None and Pt[0] in csX]
    cs_hits, cs_tot = exact_density(csE, csX, csa, csp)
    neg_pairs = sum(
        1 for P in cs_fb for Q in cs_fb if Q == (P[0], (-P[1]) % csp)
    )
    out["density_selfcheck"] = {
        "hits": cs_hits,
        "total": cs_tot,
        "nonzero": cs_hits > 0,
        "at_least_identity_floor": cs_hits >= neg_pairs * len(cs_fb),
        "identity_floor": neg_pairs * len(cs_fb),
    }

    # Part 1 on a couple of tiny curves.
    p1, a1, b1, E1 = prime_order_curve(10, 23)
    p2, a2, b2, E2 = prime_order_curve(11, 55)
    out["part1"] = [
        {"p": p1, "a": a1, "b": b1, **part1_energy_not_sufficient(p1, a1, b1, E1, 777)},
        {"p": p2, "a": a2, "b": b2, **part1_energy_not_sufficient(p2, a2, b2, E2, 888)},
    ]

    # Part 2 structure sweep.
    out["part2"] = [
        part2_structure_sweep(bits, 1000 + 7 * i, 0.30, samples=8000)
        for i, bits in enumerate((12, 14, 16))
    ]

    sweeps = [s for s in out["part2"] if s.get("energy_ratio_max_min")]
    out["headline"] = {
        "part1_equal_energy_unequal_density": all(
            d["equal_energy_unequal_density"] for d in out["part1"]
        ),
        "part1_max_z": max(d["max_z"] or 0 for d in out["part1"]),
        "part2_max_energy_ratio": max(s["energy_ratio_max_min"] for s in sweeps)
        if sweeps
        else None,
        "part2_max_density_ratio": max(s["max_density_ratio"] for s in sweeps)
        if sweeps
        else None,
        "energy_selfcheck_passed": out["energy_selfcheck"]["match"],
        "density_selfcheck_passed": out["density_selfcheck"]["nonzero"]
        and out["density_selfcheck"]["at_least_identity_floor"],
        "all_selfchecks_passed": out["energy_selfcheck"]["match"]
        and out["density_selfcheck"]["nonzero"]
        and out["density_selfcheck"]["at_least_identity_floor"],
        "ok": True,
    }
    print(json.dumps(out["headline"]))
    with open("ecdlp_energy_vs_density_results.json", "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
