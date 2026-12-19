#!/usr/bin/env python3
"""Pack the T-2251 fresh 2,000-run grid into a compact data-only b85 file.

Reads rows_t2251.csv and specs_t2251.tsv (fresh engine output and grid), computes
prod=J*lag2_16m, deep=(prod>32,000,000), m=ceil(P*lag2_16m/16,000,000) and
cap=floor(16,000,000*m/P) for detP P>0, and writes rows_t2251.lzma.b85 plus
provenance_t2251.json. No peer code executed.
"""
import base64, csv, hashlib, json, lzma, os, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SALTS = ["start0", "salt247", "salt248", "salt249", "salt250"]


def main():
    specs = {int(x["idx"]): (int(x["curve"]), int(x["J"]), int(x["table"]))
             for x in csv.DictReader(open(os.path.join(HERE, "specs_t2251.tsv")))}
    rows = list(csv.DictReader(open(os.path.join(HERE, "rows_t2251.csv"))))
    assert len(specs) == 400 and len(rows) == 2000
    blob = bytearray(struct.pack("<8sQ", b"T2251P01", len(rows)))
    records = []
    for x in rows:
        idx = int(x["idx"]); cv, J, tb = specs[idx]
        assert int(x["J"]) == J
        P = int(x["detp"]); l16 = int(x["lag2_16m"]); dets = int(x["dets"])
        salt = x["salt"]; assert salt in SALTS
        prod = J * l16; deep = 1 if prod > 32_000_000 else 0
        cls = 2 if deep else (1 if prod > 3_200_000 else 0)
        m = (P * l16 + 16_000_000 - 1) // 16_000_000 if P > 0 else 0
        cap = (16_000_000 * m // P) if P > 0 else 0
        assert P < 256 and J < 256 and cv < 256 and tb < 65536 and l16 < (1 << 32)
        assert dets < (1 << 32) and cap < (1 << 32) and prod < (1 << 32) and m < 256
        blob += struct.pack("<BBBHBI BIII B".replace(" ", ""),
                            SALTS.index(salt), J, cv, tb, P, l16, m, cap, dets, prod, cls)
        records.append((idx, salt, J, cv, tb, P, l16, m, cap, dets, prod, cls))
    assert len(blob) == 16 + 2000 * 24
    b85 = base64.b85encode(lzma.compress(bytes(blob), preset=9))
    open(os.path.join(HERE, "rows_t2251.lzma.b85"), "wb").write(b85)
    meta = {
        "task": "T-2251", "dataonly": True, "magic": "T2251P01", "rows": 2000,
        "layout": "8s magic + Q rows=2000 + 24 bytes/row: B salt_code, B J, B curve, H table, B detP_P, I lag2_16m, B m, I cap, I dets, I prod, B class(0 clean,1 mild,2 deep)",
        "salts": SALTS,
        "grid": {"curves": 20, "J": [8, 16, 32, 64], "specs_per_J": 100,
                 "specs_per_curve_per_J": 5, "specs": 400, "salts_count": 5,
                 "runs": 2000, "table_blocks": {"8": [5740, 5839], "16": [5840, 5939],
                                                "32": [5940, 6039], "64": [6040, 6139]},
                 "table_formula": "table=base_J+5*curve+k, k=0..4",
                 "additions_per_run": 16000000},
        "engine": {"source": "g6_t2251.rs", "checkpoint_validation": "708/708 numeric comparisons match t2037_s0_checkpoints.csv on orig118.tsv x start0",
                   "runner": "rustc --edition 2021 -O -C opt-level=3 -C codegen-units=1 -C target-cpu=native g6_t2251.rs -o g6_t2251.exe"},
        "arithmetic_note": "Task text says 100 specs/J x 4 J x 4 salts = 2,000 runs, but that product is 1,600. To meet the stated 2,000-run total and expected rates while keeping 100 specs/J (5/curve/J), five salts (start0 + salt247..salt250) were run (2,000 runs); the specified 4-salt subset (start0+salt247..249, 1,600 runs) is also reported.",
        "bytes": len(b85), "sha256": hashlib.sha256(b85).hexdigest(),
    }
    json.dump(meta, open(os.path.join(HERE, "provenance_t2251.json"), "w", encoding="ascii"),
              indent=1, sort_keys=True)
    print("raw", len(blob), "b85", len(b85), "sha", meta["sha256"])


if __name__ == "__main__":
    main()
