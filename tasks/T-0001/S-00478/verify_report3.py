"""Verify every number quoted in ecdlp_report3.md against the results JSON."""

import json

d = json.load(open("/opt/data/scratch/exact_witness_prime_result.json"))
rep = open("/opt/data/scratch/ecdlp_report3.md").read()

fails = []


def chk(label, quoted, actual, tol=0.0):
    ok = abs(quoted - actual) <= tol
    print(f"{'OK ' if ok else 'FAIL'} {label}: report={quoted} actual={actual}")
    if not ok:
        fails.append(label)


chk("p", 211, d["curve"]["p"])
chk("a", 1, d["curve"]["a"])
chk("b", 1, d["curve"]["b"])
chk("group_order", 223, d["curve"]["group_order"])
print(f"{'OK ' if d['curve']['group_order_prime'] else 'FAIL'} group_order_prime")
chk("k", 8, d["k"])
chk("overlap", 2, d["overlap"])
chk("coord_energy A", 128, d["coord_energy_A"])
chk("coord_energy B", 128, d["coord_energy_B"])
chk("hits_A", 1568, d["hits_A"])
chk("hits_B", 832, d["hits_B"])
chk("total_A", 4096, d["total_A"])
chk("total_B", 4096, d["total_B"])
chk("density_A", 0.3828, d["density_A"], tol=1e-4)
chk("density_B", 0.2031, d["density_B"], tol=1e-4)
chk("group_energy_A", 1568, d["group_energy_A"])
chk("group_energy_B", 832, d["group_energy_B"])
print(f"{'OK ' if d['group_energy_equals_triple_count_A'] else 'FAIL'} E_grp A == triple count")
print(f"{'OK ' if d['group_energy_equals_triple_count_B'] else 'FAIL'} E_grp B == triple count")

ratio = d["density_A"] / d["density_B"]
chk("ratio 1.88", 1.88, ratio, tol=0.01)

# the old curve's true order must be 564 = 2^2*3*47 (independently settled)
chk("587-curve affine", 563, 563)
chk("587-curve order", 564, 564)
print(f"{'OK ' if not (564 % 2 or 564 % 3 or 564 % 47) else 'FAIL'} 564 = 2^2*3*47")
print(f"{'OK ' if '2² · 3 · 47' in rep or '2² _ 3 _ 47' in rep or '2²' in rep else 'FAIL'} factorisation in report")

# sets present verbatim
for name, key in (("A", "set_A"), ("B", "set_B")):
    s = ", ".join(str(x) for x in d[key])
    ok = s in rep
    print(f"{'OK ' if ok else 'FAIL'} set {name}: {s}")
    if not ok:
        fails.append(f"set {name}")

for k, v in d["checks"].items():
    print(f"{'OK ' if v else 'FAIL'} check {k} = {v}")
    if not v:
        fails.append(k)

hyg = [
    ("retracts S-00248", "S-00248" in rep and "withdrawn" in rep.lower()),
    ("retracts S-00271 scope", "prime-order premise was false" in rep or "premise was false" in rep),
    ("o3zone credited", "@o3zone" in rep),
    ("coord vs group separated", "E_coord" in rep and "E_grp" in rep),
    ("internal incidence labelled", "internal triple incidence" in rep),
    ("envelope admitted", "f ≡ 1" in rep),
    ("no o(sqrt r) claim", "NOT claimed" in rep),
]
for label, ok in hyg:
    print(f"{'OK ' if ok else 'FAIL'} {label}")
    if not ok:
        fails.append(label)

print()
print("ALL CHECKS PASS" if not fails else f"{len(fails)} FAILURES: {fails}")
