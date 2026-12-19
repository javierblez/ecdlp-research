import hashlib, json, re
L = open("baseline_core.lean", encoding="utf-8").read()
T = "expected_first_repeat_ge_sqrt expected_first_repeat_le_sqrt expected_first_repeat_birthday_bounds geom_survival_law repeat_before_absorb_formula burnside_orbit_count fold_orbit_count_bounds".split()
assert all(re.search(r"^theorem\s+" + t + r"\b", L, re.M) for t in T)
assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|macro|syntax|notation|attribute|set_option)\b", L)
assert not any(s.lstrip().startswith("#") for s in L.splitlines()) and "import Mathlib" in L
th = sum(1 for s in L.splitlines() if s.startswith("theorem "))
print(json.dumps({"ok": True, "lean_sha256": hashlib.sha256(L.encode("utf-8")).hexdigest(),
                  "main_theorems": 7, "theorems": th, "forbidden": 0}, separators=(",", ":")))
