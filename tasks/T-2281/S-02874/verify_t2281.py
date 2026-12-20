#!/usr/bin/env python3
"""
Fresh deterministic stdlib-only producer and verifier for T-2281:
Full pre-registered split-cell census across ALL primes 70000 < p <= 80000
(all divisors A | (p - 1), A >= 3). Pre-registered in plan note N-03450 before scanning.
Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import os
import sys
import time

P_LO = 70001
P_HI = 80000


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def build_spf(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factor_spf(n: int, spf):
    facs = {}
    while n > 1:
        q = spf[n]
        facs[q] = facs.get(q, 0) + 1
        n //= q
    return facs


def factor_general(n: int):
    facs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs


def all_divisors(facs):
    ds = [1]
    for q, e in facs.items():
        cur = []
        qe = 1
        for _ in range(e + 1):
            for x in ds:
                cur.append(x * qe)
            qe *= q
        ds = cur
    ds.sort()
    return ds


def euler_phi_spf(n: int, spf) -> int:
    res = n
    tmp = n
    while tmp > 1:
        q = spf[tmp]
        res = res // q * (q - 1)
        while tmp % q == 0:
            tmp //= q
    return res


def ord_in_fp(u: int, p: int, pm1_facs) -> int:
    d = p - 1
    for q in pm1_facs:
        while d % q == 0 and pow(u, d // q, p) == 1:
            d //= q
    return d


def find_prim_root_mod_p(p: int, pm1_facs) -> int:
    qs = list(pm1_facs.keys())
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in qs):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def find_Sp_fast(p: int, spf):
    """Find all non-universal (u, v) in (F_p^*)^2 with u + v + 1 = 0 mod p and u^p + v^p + 1 = 0 mod p^2."""
    p2 = p * p
    om = [0] * p
    om[1] = 1
    for u in range(2, p - 1):
        q = spf[u]
        if q == u:
            om[u] = pow(u, p, p2)
        else:
            om[u] = (om[q] * om[u // q]) % p2
    half = (p - 1) // 2
    res = []
    for u in range(1, half + 1):
        v = p - 1 - u
        if (om[u] + om[v] + 1) % p2 == 0:
            if (u * u + u + 1) % p != 0:
                res.append((u, v))
                if u != v:
                    res.append((v, u))
    return res


def local_val_mod_p3(u: int, v: int, p: int) -> int:
    """Exact local Teichmuller valuation mod p^3 (returns 2 if v_p == 2, >=3 if divisible by p^3)."""
    p2 = p * p
    p3 = p2 * p
    s3 = (pow(u, p2, p3) + pow(v, p2, p3) + 1) % p3
    assert s3 % p2 == 0
    return 3 if s3 == 0 else 2


def modular_resultant_split_prime(A: int, reps, q: int):
    """
    For prime q == 1 (mod A), compute Res(Phi_A(X), X^a + X^b + 1) mod q
    for every (a, b) in reps using primitive A-th root z in F_q^*.
    """
    q_facs = factor_general(q - 1)
    g_q = find_prim_root_mod_p(q, q_facs)
    z = pow(g_q, (q - 1) // A, q)
    # Precompute powers z^0 .. z^{A-1}
    zp = [1] * A
    cur = 1
    for i in range(1, A):
        cur = (cur * z) % q
        zp[i] = cur
    assert (cur * z) % q == 1
    U_A = [u for u in range(1, A) if math.gcd(u, A) == 1]
    res_list = []
    for (a, b) in reps:
        prod = 1
        for u in U_A:
            val = zp[(u * a) % A] + zp[(u * b) % A] + 1
            if val >= q:
                val -= q
                if val >= q:
                    val -= q
            prod = (prod * val) % q
        res_list.append(prod)
    return res_list


def find_legendre_cert(A: int, reps, expect_nonsquare: bool):
    """
    Find prime(s) q == 1 (mod A) certifying nonsquare (Legendre -1) or square (+1 on first 3 primes).
    """
    checked = []
    q = A + 1
    while len(checked) < (20 if expect_nonsquare else 3):
        if is_prime(q):
            rvals = modular_resultant_split_prime(A, reps, q)
            assert len(set(rvals)) == 1, f"Affine class resultant mismatch mod {q}: {rvals}"
            rv = rvals[0]
            if rv != 0:
                leg = pow(rv, (q - 1) // 2, q)
                leg_sign = 1 if leg == 1 else -1
                checked.append({"q": q, "res_mod_q": rv, "legendre": leg_sign})
                if expect_nonsquare and leg_sign == -1:
                    return {"q": q, "res_mod_q": rv, "legendre": -1, "nonsquare": True}
        q += A
    # If not found -1 (e.g. square inherited class), return summary of first 3 primes
    all_sq = all(c["legendre"] == 1 for c in checked[:3])
    return {
        "q": checked[0]["q"],
        "res_mod_q": checked[0]["res_mod_q"],
        "legendre": checked[0]["legendre"],
        "first3_qs": [c["q"] for c in checked[:3]],
        "first3_legendre": [c["legendre"] for c in checked[:3]],
        "nonsquare": not all_sq,
    }


def extgcd_int(a: int, b: int):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def same_unit_orbit_o1(a1: int, b1: int, a2: int, b2: int, A: int, L: int) -> bool:
    """
    O(1) exact test whether (a2, b2) == (r*a1 mod A, r*b1 mod A) for some r in U_A,
    given gcd(a1, b1, A) == gcd(a2, b2, A) == A // L.
    """
    step = A // L
    if a1 % step != 0 or b1 % step != 0 or a2 % step != 0 or b2 % step != 0:
        return False
    x1, y1 = a1 // step, b1 // step
    x2, y2 = a2 // step, b2 // step
    g, u, v = extgcd_int(x1, y1)
    # gcd(g, L) == 1 since gcd(x1, y1, L) == 1
    inv_g = pow(g, -1, L)
    r = ((u * x2 + v * y2) * inv_g) % L
    return math.gcd(r, L) == 1 and (r * x1) % L == x2 and (r * y1) % L == y2


def s3_images(a: int, b: int, A: int):
    return [
        (a % A, b % A),
        (b % A, a % A),
        ((-a) % A, (b - a) % A),
        ((b - a) % A, (-a) % A),
        ((-b) % A, (a - b) % A),
        ((a - b) % A, (-b) % A),
    ]


def analyze_cell_orbits(A: int, active_items, spf):
    """
    active_items: list of (a, b, u, v, L, val) for cell (p, A).
    O(|active|^2) exact orbit decomposition, hist, P, affine classes (zero O(L) loops).
    """
    phi_A = euler_phi_spf(A, spf)
    items = sorted(active_items)
    n = len(items)
    visited = [False] * n
    orbits = []

    for i in range(n):
        if visited[i]:
            continue
        a, b, u, v, L, val = items[i]
        phi_L = euler_phi_spf(L, spf)
        K_L = phi_A // phi_L
        inter_idx = [i]
        visited[i] = True
        for j in range(i + 1, n):
            if not visited[j] and items[j][4] == L:
                if same_unit_orbit_o1(a, b, items[j][0], items[j][1], A, L):
                    visited[j] = True
                    inter_idx.append(j)
        vals_in_inter = sorted({items[k][5] for k in inter_idx})
        orbits.append({
            "sample_ab": [a, b],
            "L": L,
            "size": phi_L,
            "h": K_L * len(inter_idx),
            "inter_size": len(inter_idx),
            "vals": vals_in_inter,
        })

    # Group orbits into U_A x S_3 affine classes via O(1) exact equivalence
    m = len(orbits)
    uf_parent = list(range(m))

    def find(x):
        while uf_parent[x] != x:
            uf_parent[x] = uf_parent[uf_parent[x]]
            x = uf_parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            uf_parent[ry] = rx

    for i in range(m):
        L = orbits[i]["L"]
        a, b = orbits[i]["sample_ab"]
        imgs = s3_images(a, b, A)
        for j in range(i + 1, m):
            if orbits[j]["L"] == L and find(i) != find(j):
                aj, bj = orbits[j]["sample_ab"]
                if any(same_unit_orbit_o1(sa, sb, aj, bj, A, L) for (sa, sb) in imgs):
                    union(i, j)

    cls_map = {}
    for idx in range(m):
        cls_map.setdefault(find(idx), []).append(idx)

    affine_classes = []
    for oids in sorted(cls_map.values(), key=lambda xs: (orbits[xs[0]]["L"], orbits[xs[0]]["sample_ab"])):
        affine_classes.append({
            "orbit_count": len(oids),
            "L": orbits[oids[0]]["L"],
            "size": orbits[oids[0]]["size"],
            "h": orbits[oids[0]]["h"],
            "reps": [orbits[i]["sample_ab"] for i in oids],
            "vals": sorted({v for i in oids for v in orbits[i]["vals"]}),
        })

    hist = {}
    P_total = 0
    for o in orbits:
        P_total += o["size"]
        hk = str(o["h"])
        hist[hk] = hist.get(hk, 0) + o["size"]

    return phi_A, P_total, hist, orbits, affine_classes


def main():
    t0 = time.time()
    spf = build_spf(P_HI + 100)
    primes = [p for p in range(P_LO, P_HI + 1, 2) if is_prime(p)]

    total_cells = 0
    positive_rows = []
    mixed_details = []
    parentless_packets = {}
    parentless_anomalies = 0
    val_ne_2_count = 0

    for p in primes:
        pm1_facs = factor_spf(p - 1, spf)
        divs = [A for A in all_divisors(pm1_facs) if A >= 3]
        total_cells += len(divs)

        sp = find_Sp_fast(p, spf)
        if not sp:
            continue

        # Compute exact discrete logs for this hit prime p
        g_p = find_prim_root_mod_p(p, pm1_facs)
        dlog = [0] * p
        cur = 1
        for i in range(p - 1):
            dlog[cur] = i
            cur = (cur * g_p) % p

        # Precompute (u, v, L, val) for each pair in S_p
        sp_info = []
        for (u, v) in sp:
            L = math.lcm(ord_in_fp(u, p, pm1_facs), ord_in_fp(v, p, pm1_facs))
            val = local_val_mod_p3(u, v, p)
            if val != 2:
                val_ne_2_count += 1
            sp_info.append((u, v, L, val))

        # Evaluate every divisor A | (p - 1), A >= 3
        pos_by_A = {}
        for A in divs:
            step = (p - 1) // A
            active = []
            for (u, v, L, val) in sp_info:
                if A % L == 0:
                    du = dlog[u]
                    dv = dlog[v]
                    assert du % step == 0 and dv % step == 0
                    active.append((du // step, dv // step, u, v, L, val))
            if not active:
                continue

            phi_A, P_total, hist, orbits, affine_classes = analyze_cell_orbits(A, active, spf)
            distinct_Ls = sorted({it[4] for it in active})
            pos_parents = [A0 for A0 in pos_by_A if A % A0 == 0]
            has_parent = len(pos_parents) > 0
            has_prim = (A in distinct_Ls)

            visible_mixed = len(hist) >= 2
            hidden_mixed = (not visible_mixed) and has_parent and has_prim
            is_mixed = visible_mixed or hidden_mixed

            # Check parentless packets
            if not has_parent:
                if P_total % (6 * phi_A) == 0 and len(hist) == 1 and "1" in hist:
                    t_pkt = P_total // (6 * phi_A)
                    parentless_packets[str(t_pkt)] = parentless_packets.get(str(t_pkt), 0) + 1
                else:
                    parentless_anomalies += 1

            row = {
                "p": p, "A": A, "phi": phi_A, "P": P_total,
                "hist": hist, "visible_mixed": visible_mixed, "hidden_mixed": hidden_mixed,
                "proper_order": A < (p - 1),
                "has_parent": has_parent, "has_prim": has_prim,
                "distinct_Ls": distinct_Ls,
            }
            pos_by_A[A] = (row, orbits, affine_classes)
            positive_rows.append(row)

            if is_mixed:
                # Decompose against ALL positive proper divisor parents
                parents_info = []
                for A0 in pos_parents:
                    prow, _, _ = pos_by_A[A0]
                    parents_info.append({
                        "A0": A0, "phi0": prow["phi"], "P0": prow["P"],
                        "m": A // A0, "K": phi_A // prow["phi"],
                        "parent_is_mixed": prow["visible_mixed"] or prow["hidden_mixed"],
                        "parent_proper_order": A0 < (p - 1),
                        "is_half_parent": (A == 2 * A0),
                    })
                # Minimal positive parents = distinct L < A
                min_parents = [L for L in distinct_Ls if L < A]
                inherited_P = sum(o["size"] for o in orbits if o["L"] < A)
                leftover_P = sum(o["size"] for o in orbits if o["L"] == A)
                assert inherited_P + leftover_P == P_total

                # Check if pure inherited copy of a mixed parent (same P and hist, leftover 0)
                copy_parents = [
                    pi["A0"] for pi in parents_info
                    if pi["parent_is_mixed"] and pi["P0"] == P_total and pos_by_A[pi["A0"]][0]["hist"] == hist
                ]
                if leftover_P == 0 and copy_parents:
                    mtype = "inherited_mixed_copy"
                elif leftover_P == 0 and len(min_parents) >= 2:
                    mtype = "multi_parent_zero_leftover_union"
                elif leftover_P > 0 and len(min_parents) == 1:
                    t_left = leftover_P // (6 * phi_A) if leftover_P % (6 * phi_A) == 0 else -1
                    mtype = f"single_parent_packet_t{t_left}"
                elif leftover_P > 0 and len(min_parents) >= 2:
                    t_left = leftover_P // (6 * phi_A) if leftover_P % (6 * phi_A) == 0 else -1
                    mtype = f"multi_parent_packet_t{t_left}"
                else:
                    mtype = "other_anomaly"

                # Modular Legendre certificates for every affine class in child AND each minimal parent!
                child_class_certs = []
                for ac in affine_classes:
                    is_prim_cls = (ac["L"] == A)
                    K_cls = phi_A // euler_phi_spf(ac["L"], spf)
                    expect_ns = is_prim_cls or (K_cls % 2 == 1)
                    cert = find_legendre_cert(A, ac["reps"], expect_nonsquare=expect_ns)
                    child_class_certs.append({
                        "L": ac["L"], "is_primitive": is_prim_cls, "orbit_count": ac["orbit_count"],
                        "size": ac["size"], "h": ac["h"], "vals": ac["vals"], "K_from_L": K_cls,
                        "cert": cert,
                    })

                parent_certs = []
                for L0 in min_parents:
                    _, _, p_ac = pos_by_A[L0]
                    for ac in p_ac:
                        if ac["L"] == L0:
                            cert = find_legendre_cert(L0, ac["reps"], expect_nonsquare=True)
                            parent_certs.append({
                                "A0": L0, "orbit_count": ac["orbit_count"], "size": ac["size"],
                                "h": ac["h"], "vals": ac["vals"], "cert": cert,
                            })

                # Check T1 law on leftover packet (if leftover_P > 0)
                left_orbits = [o for o in orbits if o["L"] == A]
                left_classes = [cc for cc in child_class_certs if cc["is_primitive"]]
                t1_leftover_ok = True
                if leftover_P > 0:
                    if leftover_P % (6 * phi_A) != 0:
                        t1_leftover_ok = False
                    else:
                        t_l = leftover_P // (6 * phi_A)
                        if (
                            len(left_orbits) != 6 * t_l
                            or any(o["size"] != phi_A or o["h"] != 1 or o["vals"] != [2] for o in left_orbits)
                            or any(cc["orbit_count"] != 6 or not cc["cert"]["nonsquare"] for cc in left_classes)
                        ):
                            t1_leftover_ok = False
                # Check T1 law on inherited components (each minimal parent L0 lifts to h = K = phi(A)/phi(L0), val 2)
                inh_orbits = [o for o in orbits if o["L"] < A]
                t1_inherited_ok = all(
                    o["size"] == euler_phi_spf(o["L"], spf)
                    and o["h"] == phi_A // euler_phi_spf(o["L"], spf)
                    and o["vals"] == [2]
                    for o in inh_orbits
                )

                mixed_details.append({
                    "p": p, "A": A, "phi": phi_A, "P": P_total, "hist": hist,
                    "visible_mixed": visible_mixed, "hidden_mixed": hidden_mixed,
                    "proper_order": A < (p - 1),
                    "type": mtype,
                    "min_parents": min_parents,
                    "all_positive_parents": parents_info,
                    "inherited_P": inherited_P,
                    "leftover_P": leftover_P,
                    "leftover_t": (leftover_P // (6 * phi_A)) if (leftover_P > 0 and leftover_P % (6 * phi_A) == 0) else 0,
                    "affine_class_sizes": [ac["orbit_count"] for ac in affine_classes],
                    "child_class_certs": child_class_certs,
                    "parent_certs": parent_certs,
                    "t1_inherited_ok": t1_inherited_ok,
                    "t1_leftover_ok": t1_leftover_ok,
                })

    base_dir = os.path.dirname(os.path.abspath(__file__))
    rows_path = os.path.join(base_dir, "rows_t2281.json")
    shipped = {
        "range": [P_LO, P_HI],
        "primes_count": len(primes),
        "total_cells": total_cells,
        "positive_rows": positive_rows,
        "mixed_details": mixed_details,
    }
    if "--write-rows" in sys.argv:
        with open(rows_path, "w", encoding="utf-8") as fp:
            json.dump(shipped, fp, separators=(",", ":"))
    if os.path.exists(rows_path):
        assert json.load(open(rows_path, "r", encoding="utf-8")) == shipped, "Shipped rows_t2281.json mismatch"

    visible_cnt = sum(1 for m in mixed_details if m["visible_mixed"])
    hidden_cnt = sum(1 for m in mixed_details if m["hidden_mixed"])
    proper_order_mixed = [[m["p"], m["A"], m["type"]] for m in mixed_details if m["proper_order"]]
    type_counts = {}
    for m in mixed_details:
        type_counts[m["type"]] = type_counts.get(m["type"], 0) + 1
    t1_all_ok = all(m["t1_inherited_ok"] and m["t1_leftover_ok"] for m in mixed_details)
    allowed_types = {
        "single_parent_packet_t1", "single_parent_packet_t2",
        "multi_parent_zero_leftover_union", "inherited_mixed_copy",
    }
    t2_all_standard = all(m["type"] in allowed_types for m in mixed_details)
    # Count half-parent (A = 2*A0) among single-parent mixed cells
    half_parent_mixed = sum(
        1 for m in mixed_details
        if any(pi["is_half_parent"] for pi in m["all_positive_parents"])
    )

    elapsed = round(time.time() - t0, 2)
    out = {
        "ok": True,
        "prime_range": [primes[0], primes[-1]],
        "primes_scanned": len(primes),
        "total_split_cells": total_cells,
        "positive_cells": len(positive_rows),
        "mixed_total": len(mixed_details),
        "visible_mixed": visible_cnt,
        "hidden_mixed": hidden_cnt,
        "proper_order_mixed_count": len(proper_order_mixed),
        "proper_order_mixed": proper_order_mixed,
        "mixed_type_counts": type_counts,
        "half_parent_mixed_count": half_parent_mixed,
        "parentless_packets": parentless_packets,
        "parentless_anomalies": parentless_anomalies,
        "val_ne_2_count": val_ne_2_count,
        "t1_all_ok": t1_all_ok,
        "t2_standard_types_exhaust": t2_all_standard,
        "h1_maximal_order_holds": (len(proper_order_mixed) == 0),
        "outcome": "supports" if (t1_all_ok and t2_all_standard and parentless_anomalies == 0) else "refutes",
    }
    print(f"Verified T-2281 in {elapsed}s: {len(primes)} primes, {total_cells} cells, {len(positive_rows)} positives, {len(mixed_details)} mixed (vis={visible_cnt}, hid={hidden_cnt})")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
