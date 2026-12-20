#!/usr/bin/env python3
import hashlib
import json
from pathlib import Path
from curvegen import curve_for_prime, is_prime

rows = []
for bits in (20, 24, 28, 32):
    top = 1 << bits
    start = top - top // 7
    start -= (start - 1) % 6
    found = 0
    for p in range(start, top // 2, -6):
        if not is_prime(p):
            continue
        curve = curve_for_prime(p, bits)
        if curve is None:
            continue
        seed = int.from_bytes(hashlib.sha256(f"T-2394|{bits}|{found}|v1".encode()).digest()[:8], "big")
        rows.append({"id": f"c{bits}_{found}", "bits": bits, "index": found,
                     "a": 0, "seed": seed, **curve})
        found += 1
        if found == 3:
            break
    assert found == 3, bits
Path("t2394/curves.json").write_text(json.dumps({"curves": rows}, indent=2) + "\n")
with Path("t2394/curves.tsv").open("w") as out:
    cols = ["id", "bits", "index", "p", "a", "b", "r", "Px", "Py", "seed"]
    out.write(" ".join(cols) + "\n")
    for row in rows:
        out.write(" ".join(str(row[k]) for k in cols) + "\n")
print(json.dumps({"curves": len(rows), "by_bits": {b: sum(r["bits"] == b for r in rows) for b in (20, 24, 28, 32)}}))
