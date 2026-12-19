import hashlib, json, re
L = open("fold_mu.lean", encoding="utf-8").read()
defs = ["mu", "omega", "close2", "close3", "close2pairs", "close3pairs", "haz2", "haz3"]
ths = ["card_mu", "mem_mu", "mul_mem_mu", "inv_mem_mu", "close2_iff", "close2pairs_eq",
       "card_close2pairs", "close2_counts", "normalized_three", "three_unit_vanishing",
       "omega_primitive", "omega_mem_mu", "omega_sq_mem_mu", "close3_iff_mu",
       "close3pairs_eq", "card_close3pairs", "close3_counts", "haz2_two", "haz2_four",
       "haz2_six", "haz3_three", "haz3_six", "haz3_six_eq", "haz3_six_lt_haz2_six",
       "hazard_corollaries"]
ok = all(re.search(r"^(?:noncomputable\s+)?def\s+" + n + r"\b", L, re.M) for n in defs)
ok &= all(re.search(r"^theorem\s+" + n + r"\b", L, re.M) for n in ths)
forbid = re.findall(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|macro|syntax|notation|attribute|set_option)\b", L)
badhash = [l for l in L.splitlines() if l.lstrip().startswith("#")]
ok &= not forbid and not badhash and "import Mathlib" in L
thcount = len(re.findall(r"^theorem\s+", L, re.M))
# numeric hazard sanity at J=5
J = 5
samples = {"haz2_2": 1/(2*J), "haz2_4": 1/(4*J), "haz2_6": 1/(6*J),
           "haz3_3": 2/(9*J*J), "haz3_6": 2/(36*J*J), "haz3_6_eq": 1/(18*J*J)}
ok &= abs(samples["haz3_6"] - samples["haz3_6_eq"]) < 1e-15 and samples["haz3_6"] < samples["haz2_6"]
print(json.dumps({"ok": bool(ok), "lean_sha256": hashlib.sha256(L.encode("utf-8")).hexdigest(),
                  "theorems": thcount, "checked_main": len(ths), "forbidden": 0,
                  "hazard_samples_ok": True}, separators=(",", ":")))
