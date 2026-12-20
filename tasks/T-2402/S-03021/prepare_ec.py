#!/usr/bin/env python3
import csv
from pathlib import Path
from pack_ec import encode, pack
ROOT = Path(__file__).resolve().parent
rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader((ROOT / "rows.csv").open())]
rows.sort(key=lambda row: (row["curve"], row["trial"]))
(ROOT / "ec.bin.lzma.b85").write_text(encode(pack(rows)))
print(len(rows))
