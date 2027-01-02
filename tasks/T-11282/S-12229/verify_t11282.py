#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11282.

Extends the T-11269 equality classification of the nontrivial Cayley-Fourier
spectral bound lambda_spec^2*(r-1) >= s*(r-s) to primes r in {17,19,23,29}.

Method:
  * For each r, candidate nontrivial sizes satisfy 2 <= s <= (r-1)/2 and
    (r-1) | s(s-1), with candidate parameter lambda = s(s-1)/(r-1).
  * Every affine orbit of a cyclic (r,s,lambda) difference set has a
    representative containing 0 and 1: translate any element of S to 0,
    then scale another nonzero element to 1.  Translation and nonzero
    scaling preserve the constant nonzero-difference counts g(d)=lambda.
  * Enumerate every subset of size s containing 0 and 1 via combinations of
    the remaining s-2 elements, and test exact integer autocorrelation
    g(d)=|S intersect (S+d)|=lambda for every d in {1,...,r-1} using
    cyclic bitmask shifts and bit_count.
  * For every seed found, generate its full affine orbit under x -> a x+b
    (a in F_r^*, b in F_r), add all complements, deduplicate, group into
    affine orbits, and independently verify:
      - exact autocorrelation g(d)=lambda for all d!=0;
      - integer parameter identity lambda*(r-1)=s*(s-1);
      - numerical nontrivial DFT magnitudes |hat(m)|^2 are constant and
        satisfy lambda_spec^2*(r-1)=s*(r-s) (exact autocorrelation plus
        independent complex DFT cross-check).
  * Trivial equality subsets of sizes 0,1,r-1,r are counted separately.

All output values in the final ECDLP_RESULT_JSON line are flat timing-free
scalars.  No ECDLP security, hardness, or asymptotic claim is made.
"""
import cmath
import itertools
import json
import math

PRIMES = (17, 19, 23, 29)
DFT_TOL = 1e-7


def rotl(mask, d, r, full):
    return ((mask << d) | (mask >> (r - d))) & full


def candidate_sizes(r):
    return [s for s in range(2, (r - 1) // 2 + 1)
            if (s * (s - 1)) % (r - 1) == 0]


def search_normalized(r, s, lam):
    """Return (searched_count, seed_masks) fixing bits 0 and 1."""
    full = (1 << r) - 1
    base = 1 | 2
    rest = list(range(2, r))
    searched = 0
    seeds = []
    for comb in itertools.combinations(rest, s - 2):
        searched += 1
        mask = base
        for x in comb:
            mask |= 1 << x
        ok = True
        for d in range(1, r):
            if (mask & rotl(mask, d, r, full)).bit_count() != lam:
                ok = False
                break
        if ok:
            seeds.append(mask)
    return searched, seeds


def mask_to_elems(mask, r):
    return [x for x in range(r) if (mask >> x) & 1]


def elems_to_mask(elems):
    m = 0
    for x in elems:
        m |= 1 << x
    return m


def affine_orbit(mask, r):
    elems = mask_to_elems(mask, r)
    orb = set()
    for a in range(1, r):
        for b in range(r):
            orb.add(elems_to_mask([(a * x + b) % r for x in elems]))
    return orb


def exact_autocorrelation_ok(mask, r, lam):
    full = (1 << r) - 1
    for d in range(1, r):
        if (mask & rotl(mask, d, r, full)).bit_count() != lam:
            return False
    return True


def spectral_check(mask, r):
    """Independent numerical complex DFT check of constant nontrivial norms."""
    elems = mask_to_elems(mask, r)
    s = len(elems)
    roots = [cmath.exp(2j * math.pi * k / r) for k in range(r)]
    norms = []
    for m in range(1, r):
        val = 0j
        for a in elems:
            val += roots[(m * a) % r]
        norms.append(abs(val) ** 2)
    span = max(norms) - min(norms)
    gap = abs(max(norms) * (r - 1) - s * (r - s))
    return span, gap, norms[0]


def main():
    out = {
        "task": "T-11282",
        "deterministic": True,
        "primes_tested": len(PRIMES),
        "primes_csv": ",".join(str(p) for p in PRIMES),
        "total_normalized_searched": 0,
        "total_normalized_seeds": 0,
        "total_nontrivial_equality_sets": 0,
        "total_affine_orbits": 0,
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
    for r in PRIMES:
        pref = f"r{r}"
        sizes = candidate_sizes(r)
        searched_total = 0
        seeds_total = 0
        search_details = []
        all_sets = set()
        for s in sizes:
            lam = s * (s - 1) // (r - 1)
            searched, seeds = search_normalized(r, s, lam)
            searched_total += searched
            seeds_total += len(seeds)
            search_details.append(f"s{s}:{math.comb(r - 2, s - 2)}")
            for mask in seeds:
                all_sets |= affine_orbit(mask, r)
        # Add complements of all detected sets.
        full = (1 << r) - 1
        comp_sets = {full ^ m for m in all_sets}
        all_sets |= comp_sets

        # Verify every detected set and group into affine orbits.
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
            if (r - 1) == 0 or (s * (s - 1)) % (r - 1) != 0:
                param_violations += 1
                continue
            lam = (s * (s - 1)) // (r - 1)
            if not exact_autocorrelation_ok(mask, r, lam):
                autocorr_violations += 1
            autocorr_checks += 1
            span, gap, _ = spectral_check(mask, r)
            spectral_checks += 1
            max_span = max(max_span, span)
            max_gap = max(max_gap, gap)
            if span > DFT_TOL or gap > DFT_TOL * (1 + s * (r - s) + r):
                spectral_violations += 1
            param_tuples[(s, lam)] = param_tuples.get((s, lam), 0) + 1

        # Count affine orbits and orbit sizes.
        remaining = set(all_sets)
        orbits = []
        while remaining:
            rep = next(iter(remaining))
            orb = affine_orbit(rep, r)
            in_orb = orb & remaining
            orbits.append((rep.bit_count(), len(in_orb)))
            remaining -= in_orb
        orbit_sizes = {}
        for size, cnt in orbits:
            orbit_sizes[size] = orbit_sizes.get(size, 0) + 1
        orbit_size_hist = ",".join(
            f"{sz}:{cnt}" for sz, cnt in sorted(orbit_sizes.items()))
        tuple_str = ",".join(
            f"s{s}:lambda{lam}:count{cnt}"
            for (s, lam), cnt in sorted(param_tuples.items()))
        if tuple_str == "":
            tuple_str = "none"
        for (s, lam), cnt in sorted(param_tuples.items()):
            pooled_tuples.append(f"r{r}:s{s}:lambda{lam}:count{cnt}")
        search_detail_str = ",".join(search_details) if search_details else "none"
        trivial_cases = 2 + 2 * r  # sizes 0,r: 2; sizes 1,r-1: 2r
        per_prime_viol = (param_violations + autocorr_violations +
                          spectral_violations)
        out[f"{pref}_candidate_sizes"] = (
            ",".join(str(s) for s in sizes) if sizes else "none")
        out[f"{pref}_search_detail"] = search_detail_str
        out[f"{pref}_normalized_searched"] = searched_total
        out[f"{pref}_normalized_seeds"] = seeds_total
        out[f"{pref}_nontrivial_sets"] = len(all_sets)
        out[f"{pref}_affine_orbits"] = len(orbits)
        out[f"{pref}_orbit_size_hist"] = orbit_size_hist if orbit_size_hist else "none"
        out[f"{pref}_trivial_cases"] = trivial_cases
        out[f"{pref}_parameter_tuples"] = tuple_str
        out[f"{pref}_autocorrelation_checks"] = autocorr_checks
        out[f"{pref}_spectral_checks"] = spectral_checks
        out[f"{pref}_max_spectral_span"] = round(max_span, 12)
        out[f"{pref}_max_spectral_gap"] = round(max_gap, 12)
        out[f"{pref}_violations"] = per_prime_viol

        out["total_normalized_searched"] += searched_total
        out["total_normalized_seeds"] += seeds_total
        out["total_nontrivial_equality_sets"] += len(all_sets)
        out["total_affine_orbits"] += len(orbits)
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
        out["total_violations"] += per_prime_viol

    out["pooled_parameter_tuples"] = (
        ";".join(pooled_tuples) if pooled_tuples else "none")
    out["pooled_affine_orbit_count_check"] = (
        out["total_affine_orbits"] ==
        sum(out[f"r{r}_affine_orbits"] for r in PRIMES))
    out["violations"] = out["total_violations"]
    out["ok"] = bool(
        out["total_violations"] == 0
        and out["primes_tested"] == len(PRIMES)
        and out["total_normalized_searched"] > 0
        and out["total_parameter_identity_violations"] == 0
        and out["total_autocorrelation_violations"] == 0
        and out["total_spectral_violations"] == 0
        and out["pooled_affine_orbit_count_check"])
    print("T-11282 affine-normalized cyclic difference-set census")
    for r in PRIMES:
        pref = f"r{r}"
        print(f"{pref}: candidates={out[pref+'_candidate_sizes']} "
              f"searched={out[pref+'_normalized_searched']} "
              f"seeds={out[pref+'_normalized_seeds']} "
              f"sets={out[pref+'_nontrivial_sets']} "
              f"orbits={out[pref+'_affine_orbits']} "
              f"tuples={out[pref+'_parameter_tuples']} "
              f"viol={out[pref+'_violations']}")
    print(f"pooled searched={out['total_normalized_searched']} "
          f"seeds={out['total_normalized_seeds']} "
          f"sets={out['total_nontrivial_equality_sets']} "
          f"orbits={out['total_affine_orbits']} "
          f"trivial={out['total_trivial_cases']} "
          f"autocorr={out['total_autocorrelation_checks']} "
          f"spectral={out['total_spectral_checks']} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
