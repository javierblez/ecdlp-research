#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9178 (ECDLP.R395.H2):
S3 anharmonic cross-ratio invariance of the Legendre j-invariant.

Over F_1009, enumerates all lambda in F_p \\ {0,1}, builds the exact S3
anharmonic orbits under the generators induced by
(v-u,v), (v,u), (v,v-u), (u-v,-v), verifies j-invariance on every orbit,
checks orbit-size distribution (167 generic size 6, one size-3 orbit at
j=1728, one size-2 orbit at j=0 since p = 1 mod 3), and computes exact
group orders |E_lambda(F_p)| to confirm each orbit consists of curves
with identical order or quadratic-twist paired orders summing to 2p+2.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

P = 1009


def j_value(lam, p):
    num = 256 * pow((lam * lam - lam + 1) % p, 3, p) % p
    den = lam * lam % p * pow((1 - lam) % p, 2, p) % p
    return num * pow(den, -1, p) % p


def orbit_of(lam, p):
    seen = {lam}
    stack = [lam]
    while stack:
        z = stack.pop()
        zinv = pow(z, -1, p)
        one_minus = (1 - z) % p
        om_inv = pow(one_minus, -1, p)
        nxt = (
            one_minus,          # (v-u, v)
            zinv,               # (v, u)
            om_inv,             # (v, v-u)
            one_minus,          # (u-v, -v)
        )
        for nz in nxt:
            if nz in (0, 1):
                raise RuntimeError("orbit left domain")
            if nz not in seen:
                seen.add(nz)
                stack.append(nz)
    return seen


def main():
    t0 = time.perf_counter()
    p = P
    assert p == 1009
    violations = 0

    # Exact quadratic character table via squares y^2 for 1 <= y <= (p-1)/2.
    L = [-1] * p
    L[0] = 0
    for y in range(1, (p - 1) // 2 + 1):
        L[(y * y) % p] = 1

    domain = list(range(2, p))  # F_p \ {0, 1}
    jvals = {lam: j_value(lam, p) for lam in domain}

    # Exact #E_lambda(F_p) = p + 1 + sum_x chi(x(x-1)(x-lam)).
    orders = {}
    for lam in domain:
        s = 0
        for x in range(p):
            s += L[(x * (x - 1) * (x - lam)) % p]
        orders[lam] = p + 1 + s

    seen = set()
    orbits = []
    closed_ok = True
    j_invariance_ok = True
    order_relation_ok = True
    size_hist = {}
    equal_order_orbits = 0
    twist_paired_orbits = 0
    for lam in domain:
        if lam in seen:
            continue
        orb = orbit_of(lam, p)
        # Verify orbit closed under all four generators explicitly.
        for z in orb:
            for nz in ((1 - z) % p, pow(z, -1, p),
                       pow((1 - z) % p, -1, p), (1 - z) % p):
                if nz not in orb:
                    closed_ok = False
                    violations += 1
        if any((z not in domain) for z in orb):
            violations += 1
        seen.update(orb)
        orbits.append(orb)
        size_hist[len(orb)] = size_hist.get(len(orb), 0) + 1

        js = {jvals[z] for z in orb}
        if len(js) != 1:
            j_invariance_ok = False
            violations += 1
        os_ = sorted({orders[z] for z in orb})
        if len(os_) == 1:
            equal_order_orbits += 1
        elif len(os_) == 2 and os_[0] + os_[1] == 2 * p + 2:
            twist_paired_orbits += 1
        else:
            order_relation_ok = False
            violations += 1

    all_covered = (len(seen) == len(domain) == p - 2)
    if not all_covered:
        violations += 1

    j0_members = sorted(z for z in domain if jvals[z] == 0)
    j1728_residue = 1728 % p  # 719 mod 1009
    j1728_members = sorted(z for z in domain
                           if jvals[z] == j1728_residue)
    expected_j0 = sorted(z for z in domain
                         if (z * z - z + 1) % p == 0)
    expected_j1728 = sorted({2, pow(2, -1, p), p - 1})
    j0_ok = (len(j0_members) == 2 and j0_members == expected_j0 and
             all(size_hist.get(len(orbit_of(z, p)), 0) == 1
                 for z in j0_members) and
             all(len(orbit_of(z, p)) == 2 for z in j0_members))
    j1728_ok = (len(j1728_members) == 3 and
                j1728_members == expected_j1728 and
                all(len(orbit_of(z, p)) == 3 for z in j1728_members))
    size_dist_ok = (size_hist.get(6, 0) == 167 and
                    size_hist.get(3, 0) == 1 and
                    size_hist.get(2, 0) == 1 and
                    len(orbits) == 169)
    if not (j0_ok and j1728_ok and size_dist_ok):
        violations += 1

    all_ok = (
        violations == 0
        and all_covered
        and closed_ok
        and j_invariance_ok
        and order_relation_ok
        and size_dist_ok
        and j0_ok
        and j1728_ok
    )
    out = {
        "task_id": "T-9178",
        "p": p,
        "domain_size": len(domain),
        "orbits_total": len(orbits),
        "size6_orbits": size_hist.get(6, 0),
        "size3_orbits": size_hist.get(3, 0),
        "size2_orbits": size_hist.get(2, 0),
        "all_domain_covered_ok": all_covered,
        "all_orbits_closed_ok": closed_ok,
        "all_j_invariant_ok": j_invariance_ok,
        "all_order_relation_ok": order_relation_ok,
        "equal_order_orbits": equal_order_orbits,
        "twist_paired_orbits": twist_paired_orbits,
        "j0_orbit_size": len(orbit_of(j0_members[0], p)) if j0_members else 0,
        "j0_members": ",".join(str(z) for z in j0_members),
        "j0_ok": j0_ok,
        "j1728_orbit_size":
            len(orbit_of(j1728_members[0], p)) if j1728_members else 0,
        "j1728_members": ",".join(str(z) for z in j1728_members),
        "j1728_residue": j1728_residue,
        "j1728_ok": j1728_ok,
        "size_distribution_ok": size_dist_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print("| lam | orbit size | j(lam) | #E_lam(F_p) |", file=sys.stderr)
    print("|---:|---:|---:|---:|", file=sys.stderr)
    for lam in sorted(domain)[:12]:
        print(f"| {lam} | {len(orbit_of(lam, p))} | {jvals[lam]} | "
              f"{orders[lam]} |", file=sys.stderr)
    print(
        f"Completed T-9178 in {elapsed:.3f}s; domain={len(domain)}, "
        f"orbits={len(orbits)} (sizes {size_hist}), "
        f"j0={j0_members}, j1728={j1728_members}, "
        f"equal-order orbits={equal_order_orbits}, "
        f"twist-paired orbits={twist_paired_orbits}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
