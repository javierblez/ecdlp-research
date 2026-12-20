#!/usr/bin/env python3
import json
from pathlib import Path
from compute_exact import compute
from pack_ec import encode
ROOT = Path(__file__).resolve().parent
result, policies = compute()
(ROOT / "exact.json.lzma.b85").write_text(encode(json.dumps(result, sort_keys=True).encode()))
(ROOT / "policies.json.lzma.b85").write_text(encode(json.dumps(policies, sort_keys=True).encode()))
(ROOT / "exact_analysis.json").write_text(json.dumps(result["summary"], indent=2, sort_keys=True) + "\n")
print(json.dumps({"cells": len(result["cells"]), "t5": len(result["t5"]),
                  "policy_states": sum(map(len, policies.values()))}))
