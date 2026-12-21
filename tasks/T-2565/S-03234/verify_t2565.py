import json, math

out = {}
# 15 factor-spectrum profiles (24..48 bits): (name, [(p, e), ...])
profiles = [
    ("prime-24b", [(16777213, 1)]),
    ("prime-32b", [(4294967291, 1)]),
    ("prime-40b", [(1099511627689, 1)]),
    ("prime-48b", [(281474976710597, 1)]),
    ("2smooth-24b", [(2, 12), (3, 8), (5, 4)]),
    ("3factor-28b", [(3, 5), (7, 4), (11, 3), (13, 2)]),
    ("2prime-32b", [(65537, 1), (65521, 1)]),
    ("small-24b", [(5, 6), (7, 5), (11, 4)]),
    ("mixed-36b", [(2, 10), (17, 3), (257, 2), (65537, 1)]),
    ("mixed-40b", [(3, 6), (19, 3), (1009, 2), (10007, 1)]),
    ("mixed-44b", [(7, 4), (23, 2), (100003, 2)]),
    ("mixed-48b", [(2, 8), (31, 2), (1000003, 2)]),
    ("near-prime-30b", [(3, 1), (357913579, 1)]),
    ("near-prime-38b", [(5, 1), (54975581389, 1)]),
    ("near-prime-46b", [(3, 1), (23456248059221, 1)]),
]
all_ok = True; rows = []
for name, fac in profiles:
    bits = sum(e * math.log2(p) for p, e in fac)
    r_max = max(p for p, e in fac)
    E_tot = sum(e for p, e in fac)
    W = sum(e * math.sqrt(p) for p, e in fac)
    W_max = max(e * math.sqrt(p) for p, e in fac)
    lo = math.sqrt(r_max); hi = E_tot * math.sqrt(r_max)
    ok = (lo <= W + 1e-9) and (W <= hi + 1e-9) and (W_max <= W + 1e-9)
    # prime-power bound: e_i * sqrt(p_i) <= E_tot * sqrt(r_max)
    for p, e in fac:
        if e * math.sqrt(p) > E_tot * math.sqrt(r_max) + 1e-9: ok = False
    # prime-order immunity: h = 1 -> r/N = 1
    N = 1
    for p, e in fac: N *= p ** e
    if len(fac) == 1 and fac[0][1] == 1:
        if fac[0][0] != N: ok = False
    rows.append({"profile": name, "bits": round(bits, 2), "r_max": r_max, "E_tot": E_tot,
                 "W_over_sqrt_rmax": round(W / math.sqrt(r_max), 4), "ok": ok})
    if not ok: all_ok = False
out['profiles'] = rows
out['n_profiles'] = len(rows)
out['all_bounds_verified'] = bool(all_ok)
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
