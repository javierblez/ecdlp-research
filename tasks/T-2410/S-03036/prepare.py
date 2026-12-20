#!/usr/bin/env python3
import json
from pathlib import Path
from compute import compute
from pack import encode, pack_rows
ROOT = Path(__file__).resolve().parent
result, policies = compute()
(ROOT / "rows.bin.lzma.b85").write_text(encode(pack_rows(result["cells"])))
(ROOT / "summary.json").write_text(json.dumps(result["summary"], indent=2, sort_keys=True) + "\n")
(ROOT / "policies.json").write_text(json.dumps(policies) + "\n")
print(json.dumps(result["summary"], indent=2))
