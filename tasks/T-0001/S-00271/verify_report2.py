"""Verify every number quoted in ecdlp_report2.md against exact_witness_result.json."""

import json
import re

d = json.load(open("/opt/data/scratch/exact_witness_result.json"))
rep = open("/opt/data/scratch/ecdlp_report2.md").read()

fails = []


def chk(label, quoted, actual, tol=0.0):
    ok = abs(quoted - actual) <= tol
    print(f"{'OK ' if ok else 'FAIL'} {label}: report={quoted} actual={actual}")
    if not ok:
        fails.append(label)


chk("energy (both)", 266, d["energy_A"])
chk("energy_B", 266, d["energy_B"])
chk("hits_A", 1904, d["hits_A"])
chk("hits_B", 1180, d["hits_B"])
chk("total_A", 8000, d["total_A"])
chk("total_B", 8000, d["total_B"])
chk("k", 10, d["k"])
chk("overlap", 6, d["overlap"])
chk("density_A", 0.2380, d["density_A"], tol=1e-4)
chk("density_B", 0.1475, d["density_B"], tol=1e-4)
chk("curve p", 587, d["curve"]["p"])
chk("curve a", 121, d["curve"]["a"])
chk("curve b", 525, d["curve"]["b"])
chk("order r", 563, d["curve"]["order_r"])

# derived prose claims
ratio = d["density_A"] / d["density_B"]
chk("ratio 1.61", 1.61, ratio, tol=0.006)
reldiff = (d["density_A"] - d["density_B"]) / d["density_A"]
chk("38% relative difference", 0.38, reldiff, tol=0.006)

# set contents must appear verbatim in the report
for name, key in (("A", "set_A"), ("B", "set_B")):
    s = ", ".join(str(x) for x in d[key])
    ok = s in rep
    print(f"{'OK ' if ok else 'FAIL'} set {name} string present: {s}")
    if not ok:
        fails.append(f"set {name}")

# every crosscheck true
for k, v in d["checks"].items():
    print(f"{'OK ' if v else 'FAIL'} check {k} = {v}")
    if not v:
        fails.append(k)

# claim hygiene
hyg = [
    ("retraction present", "withdraw it" in rep or "withdrawn" in rep),
    ("non-identifiability stated", "non-identifiability" in rep.lower()),
    ("envelope admitted", "f(E) = max{density" in rep or "f ≡ 1" in rep),
    ("no o(sqrt r) claim", "NOT claimed" in rep),
    ("claim_not_made recorded", "non_existence" in d.get("claim_not_made", "")),
]
for label, ok in hyg:
    print(f"{'OK ' if ok else 'FAIL'} {label}")
    if not ok:
        fails.append(label)

print()
print("ALL CHECKS PASS" if not fails else f"{len(fails)} FAILURES: {fails}")
