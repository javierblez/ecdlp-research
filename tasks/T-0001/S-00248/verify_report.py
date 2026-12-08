"""Cross-check every number quoted in ecdlp_report.md against the results JSON."""
import json
import re

d = json.load(open("/opt/data/scratch/ecdlp_energy_vs_density_results.json"))
rep = open("/opt/data/scratch/ecdlp_report.md").read()

fails = []


def chk(label, quoted, actual, tol=0.002):
    ok = abs(quoted - actual) <= tol * max(abs(actual), 1e-9)
    print(f"{'OK ' if ok else 'FAIL'} {label}: report={quoted} actual={actual}")
    if not ok:
        fails.append(label)


# ---- Part 1 table ----
p1_expected = {
    883: [(398, 0.1017, 0.1653, 7.2), (410, 0.1097, 0.1680, 6.5), (386, 0.1010, 0.1550, 6.3)],
    1031: [(390, 0.0993, 0.1583, 6.8), (406, 0.1000, 0.1590, 6.8)],
}
for blk in d["part1"]:
    p = blk["p"]
    rows = {s["energy"]: s for s in blk["top_separation"]}
    for energy, dmin, dmax, z in p1_expected.get(p, []):
        if energy not in rows:
            print(f"FAIL part1 p={p} energy={energy} NOT IN top_separation: {sorted(rows)}")
            fails.append(f"part1 {p} E={energy}")
            continue
        s = rows[energy]
        chk(f"part1 p={p} E={energy} dmin", dmin, s["min_density"], tol=0.01)
        chk(f"part1 p={p} E={energy} dmax", dmax, s["max_density"], tol=0.01)
        chk(f"part1 p={p} E={energy} z", z, s["z"], tol=0.02)

# ---- Part 2 table ----
p2_expected = {
    12: {"k": 10, "E": (198, 370, 366), "dens": (0.1549, 0.1441, 0.1526), "eratio": 1.87, "dratio": 1.00},
    14: {"k": 18, "E": (630, 2282, 1466), "dens": (0.0826, 0.0840, 0.0863), "eratio": 3.62, "dratio": 1.04},
    16: {"k": 27, "E": (1439, 7650, 4027), "dens": (0.0526, 0.0589, 0.0584), "eratio": 5.32, "dratio": 1.12},
}
for blk in d["part2"]:
    b = blk["bits"]
    exp = p2_expected[b]
    rows = {r["set"]: r for r in blk["rows"]}
    chk(f"part2 {b}b energy_ratio", exp["eratio"], blk["energy_ratio_max_min"], tol=0.01)
    chk(f"part2 {b}b density_ratio", exp["dratio"], blk["max_density_ratio"], tol=0.02)
    for name, E, dens in zip(("random", "interval", "qr"), exp["E"], exp["dens"]):
        chk(f"part2 {b}b {name} E", E, rows[name]["energy"], tol=0.001)
        chk(f"part2 {b}b {name} dens", dens, rows[name]["sampled_density"], tol=0.01)

# ---- selfchecks ----
chk("energy selfcheck value", 106, d["energy_selfcheck"]["value"], tol=0)
print("OK " if d["energy_selfcheck"]["match"] else "FAIL", "energy selfcheck match")
chk("density selfcheck hits", 420, d["density_selfcheck"]["hits"], tol=0)
chk("density selfcheck total", 1728, d["density_selfcheck"]["total"], tol=0)
chk("density identity floor", 144, d["density_selfcheck"]["identity_floor"], tol=0)

# ---- prose claims ----
prose = [
    ("k = 14", "k = 14" in rep),
    ("3000 subsets", "3000 distinct" in rep),
    ("3000 samples", "3000 samples" in rep),
    ("1.6 factor", "factor ≈ 1.6" in rep),
    ("46 s runtime", "≈ 46 s" in rep),
    ("no o(sqrt(r)) claim", "NOT claimed" in rep),
]
for label, ok in prose:
    print(f"{'OK ' if ok else 'FAIL'} prose: {label}")
    if not ok:
        fails.append(f"prose {label}")

print()
print("ALL CHECKS PASS" if not fails else f"{len(fails)} FAILURES: {fails}")
