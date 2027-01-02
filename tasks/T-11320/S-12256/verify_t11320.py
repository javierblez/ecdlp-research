#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11320.

Translation-normalized cyclic difference-set and spectral-equality census
for odd composite cyclic group orders v in {9,15,21,25}.

For each v and every candidate nontrivial small-half size
  2 <= s <= (v-1)/2 with (v-1) | s(s-1), lambda = s(s-1)/(v-1),
enumerate all s-subsets of Z/vZ containing 0 (translation normalization;
unlike the prime case no scaling to contain 1 is assumed because nonunit
differences need not be invertible). Test exact autocorrelation
g(d)=|S intersect (S+d)|=lambda for all d=1..v-1 via cyclic bitmask shifts.
For every seed found, expand under the full unit-affine group
x -> a*x+b mod v with gcd(a,v)=1, add complements, deduplicate, group into
unit-affine orbits, and independently verify exact autocorrelation, integer
parameter identity lambda*(v-1)=s(s-1), and complex DFT constant nontrivial
magnitudes / spectral equality for every detected set and complement.
Trivial equality cases of sizes 0,1,v-1,v are counted separately.

Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON with ok:true.
No ECDLP security, hardness, or asymptotic claim.
"""
import cmath
import itertools
import json
import math

GROUPS = (9, 15, 21, 25)
DFT_TOL = 1e-7


def rotl(mask, d, v, full):
    return ((mask << d) | (mask >> (v - d))) & full


def candidate_sizes(v):
    return [s for s in range(2, (v - 1) // 2 + 1)
            if (s * (s - 1)) % (v - 1) == 0]


def search_group(v, s, lam):
    full = (1 << v) - 1
    base = 1  # translation normalization: 0 in S
    rest = list(range(1, v))
    searched = 0
    seeds = []
    for comb in itertools.combinations(rest, s - 1):
        searched += 1
        mask = base
        for x in comb:
            mask |= 1 << x
        ok = True
        for d in range(1, v):
            if (mask & rotl(mask, d, v, full)).bit_count() != lam:
                ok = False
                break
        if ok:
            seeds.append(mask)
    return searched, seeds


def mask_to_elems(mask, v):
    return [x for x in range(v) if (mask >> x) & 1]


def elems_to_mask(elems):
    m = 0
    for x in elems:
        m |= 1 << x
    return m


def unit_affine_orbit(mask, v, units):
    elems = mask_to_elems(mask, v)
    orb = set()
    for a in units:
        for b in range(v):
            orb.add(elems_to_mask([(a * x + b) % v for x in elems]))
    return orb


def exact_autocorr_ok(mask, v, lam):
    full = (1 << v) - 1
    for d in range(1, v):
        if (mask & rotl(mask, d, v, full)).bit_count() != lam:
            return False
    return True


def spectral_check(mask, v):
    elems = mask_to_elems(mask, v)
    s = len(elems)
    roots = [cmath.exp(2j * math.pi * k / v) for k in range(v)]
    norms = []
    for m in range(1, v):
        val = sum(roots[(m * a) % v] for a in elems)
        norms.append(abs(val) ** 2)
    span = max(norms) - min(norms)
    gap = abs(max(norms) * (v - 1) - s * (v - s))
    return span, gap


def main():
    out = {
        "task": "T-11320",
        "deterministic": True,
        "groups_tested": len(GROUPS),
        "groups_csv": ",".join(str(v) for v in GROUPS),
        "normalization_note": "translate so 0 in S; unit scaling not used to force 1 for composite v",
        "total_normalized_searched": 0,
        "total_normalized_seeds": 0,
        "total_nontrivial_equality_sets": 0,
        "total_unit_affine_orbits": 0,
        "total_trivial_cases": 0,
        "total_parameter_identity_checks": 0,
        "total_parameter_identity_violations": 0,
        "total_autocorrelation_checks": 0,
        "total_autocorrelation_violations": 0,
        "total_spectral_checks": 0,
        "total_spectral_violations": 0,
        "max_spectral_span": 0.0,
        "max_spectral_gap": 0.0,
        "total_violations": 0,
    }
    pooled_tuples = []
    for v in GROUPS:
        pref = f"v{v}"
        units = [a for a in range(1, v) if math.gcd(a, v) == 1]
        sizes = candidate_sizes(v)
        searched_total = 0
        seeds_total = 0
        search_details = []
        all_sets = set()
        for s in sizes:
            lam = s * (s - 1) // (v - 1)
            searched, seeds = search_group(v, s, lam)
            searched_total += searched
            seeds_total += len(seeds)
            search_details.append(f"s{s}:{math.comb(v - 1, s - 1)}")
            for mask in seeds:
                all_sets |= unit_affine_orbit(mask, v, units)
        full = (1 << v) - 1
        comp_sets = {full ^ m for m in all_sets}
        all_sets |= comp_sets
        param_tuples = {}
        autocorr_checks = 0
        autocorr_violations = 0
        param_checks = 0
        param_violations = 0
        spectral_checks = 0
        spectral_violations = 0
        max_span = 0.0
        max_gap = 0.0
        for mask in sorted(all_sets):
            s = mask.bit_count()
            param_checks += 1
            if (v - 1) == 0 or (s * (s - 1)) % (v - 1) != 0:
                param_violations += 1
                continue
            lam = (s * (s - 1)) // (v - 1)
            if not exact_autocorr_ok(mask, v, lam):
                autocorr_violations += 1
            autocorr_checks += 1
            span, gap = spectral_check(mask, v)
            spectral_checks += 1
            max_span = max(max_span, span)
            max_gap = max(max_gap, gap)
            if span > DFT_TOL or gap > DFT_TOL * (1 + s * (v - s) + v):
                spectral_violations += 1
            param_tuples[(s, lam)] = param_tuples.get((s, lam), 0) + 1
        remaining = set(all_sets)
        orbits = []
        while remaining:
            rep = next(iter(remaining))
            orb = unit_affine_orbit(rep, v, units)
            in_orb = orb & remaining
            orbits.append((rep.bit_count(), len(in_orb)))
            remaining -= in_orb
        orbit_hist = {}
        for sz, cnt in orbits:
            orbit_hist[sz] = orbit_hist.get(sz, 0) + 1
        orbit_hist_str = ",".join(
            f"{sz}:{cnt}" for sz, cnt in sorted(orbit_hist.items())) or "none"
        tuple_str = ",".join(
            f"s{s}:lambda{lam}:count{cnt}"
            for (s, lam), cnt in sorted(param_tuples.items())) or "none"
        for (s, lam), cnt in sorted(param_tuples.items()):
            pooled_tuples.append(f"v{v}:s{s}:lambda{lam}:count{cnt}")
        search_detail_str = ",".join(search_details) if search_details else "none"
        trivial_cases = 2 + 2 * v
        per_viol = (param_violations + autocorr_violations +
                    spectral_violations)
        out[f"{pref}_phi_units"] = len(units)
        out[f"{pref}_candidate_sizes"] = (
            ",".join(str(s) for s in sizes) if sizes else "none")
        out[f"{pref}_search_detail"] = search_detail_str
        out[f"{pref}_normalized_searched"] = searched_total
        out[f"{pref}_normalized_seeds"] = seeds_total
        out[f"{pref}_nontrivial_sets"] = len(all_sets)
        out[f"{pref}_unit_affine_orbits"] = len(orbits)
        out[f"{pref}_orbit_size_hist"] = orbit_hist_str
        out[f"{pref}_trivial_cases"] = trivial_cases
        out[f"{pref}_parameter_tuples"] = tuple_str
        out[f"{pref}_autocorrelation_checks"] = autocorr_checks
        out[f"{pref}_spectral_checks"] = spectral_checks
        out[f"{pref}_max_spectral_span"] = round(max_span, 12)
        out[f"{pref}_max_spectral_gap"] = round(max_gap, 12)
        out[f"{pref}_violations"] = per_viol

        out["total_normalized_searched"] += searched_total
        out["total_normalized_seeds"] += seeds_total
        out["total_nontrivial_equality_sets"] += len(all_sets)
        out["total_unit_affine_orbits"] += len(orbits)
        out["total_trivial_cases"] += trivial_cases
        out["total_parameter_identity_checks"] += param_checks
        out["total_parameter_identity_violations"] += param_violations
        out["total_autocorrelation_checks"] += autocorr_checks
        out["total_autocorrelation_violations"] += autocorr_violations
        out["total_spectral_checks"] += spectral_checks
        out["total_spectral_violations"] += spectral_violations
        out["max_spectral_span"] = round(
            max(out["max_spectral_span"], max_span), 12)
        out["max_spectral_gap"] = round(
            max(out["max_spectral_gap"], max_gap), 12)
        out["total_violations"] += per_viol
    out["pooled_parameter_tuples"] = (
        ";".join(pooled_tuples) if pooled_tuples else "none")
    out["violations"] = out["total_violations"]
    out["ok"] = bool(
        out["total_violations"] == 0
        and out["groups_tested"] == len(GROUPS)
        and out["total_normalized_searched"] > 0
        and out["total_parameter_identity_violations"] == 0
        and out["total_autocorrelation_violations"] == 0
        and out["total_spectral_violations"] == 0)
    print("T-11320 composite cyclic difference-set census")
    for v in GROUPS:
        pref = f"v{v}"
        print(f"v{v}: candidates={out[pref+'_candidate_sizes']} "
              f"searched={out[pref+'_normalized_searched']} "
              f"seeds={out[pref+'_normalized_seeds']} "
              f"sets={out[pref+'_nontrivial_sets']} "
              f"orbits={out[pref+'_unit_affine_orbits']} "
              f"tuples={out[pref+'_parameter_tuples']} "
              f"viol={out[pref+'_violations']}")
    print(f"pooled searched={out['total_normalized_searched']} "
          f"seeds={out['total_normalized_seeds']} "
          f"sets={out['total_nontrivial_equality_sets']} "
          f"orbits={out['total_unit_affine_orbits']} "
          f"trivial={out['total_trivial_cases']} "
          f"autocorr={out['total_autocorrelation_checks']} "
          f"spectral={out['total_spectral_checks']} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
