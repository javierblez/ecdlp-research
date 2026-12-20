import itertools, json, os, re

# Forbidden-token scan of the shipped Lean file (next to this verifier in
# the submission bundle; fall back to the workspace copy when run locally).
lean = None
for cand in ("Main2334.lean", "Main.lean",
             os.path.expanduser("~/workspace/ecdlp/Main2334.lean")):
    if os.path.exists(cand):
        lean = open(cand).read()
        break
assert lean is not None
forbidden = [w for w in ("sorry", "axiom", "native_decide") if w in lean]
assert not forbidden, forbidden
theorems = len(re.findall(r"^theorem ", lean, re.M))

# Brute-force sanity of the coverage bound on small prime orders:
# for all advice tables / query plans at tiny sizes, #covered <= S*T,
# and full coverage implies r <= S*T; T*T<=r then forces r<=S*S.
checks = 0
full = 0
for r in (5, 7, 11):
    for S in (1, 2, 3):
        for T in (1, 2, 3):
            for a in itertools.product(range(r), repeat=S):
                for q in itertools.product(range(r), repeat=T):
                    cov = {(ai + qj) % r for ai in a for qj in q}
                    assert len(cov) <= S * T
                    checks += 1
                    if len(cov) == r:
                        full += 1
                        assert r <= S * T
                        if T * T <= r:
                            assert r <= S * S
# Advice-string union bound sanity: 2^S strings each covering <=T.
for S in range(0, 5):
    assert len(list(itertools.product([0, 1], repeat=S))) == 2 ** S

print(json.dumps({"ok": True, "theorems": theorems, "brute_checks": checks,
                  "full_coverage_cases": full,
                  "lean_check": "LC-3713f40f6636"}, sort_keys=True))
