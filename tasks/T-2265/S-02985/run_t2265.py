#!/usr/bin/env python3
"""
Driver for T-2265:
1. Validate 708/708 T-2037 start0 checkpoints + 20/20 S-02817 (T-2219) spot-checks.
2. Run 1,600 fresh primary runs: original T-2219 blocks 3040..3439 (400 specs across
   J in {8,16,32,64}) x 4 new salts 243..246 (0x53414c545f323433..36) to 16M adds
   on 3 threads with nice -n 15.
3. Combine with verified 8-salt T-2219 sequences (S-02817, read as data only) and
   pack compact binary data_pack_2265.b85 (<15 KB).
"""
import base64
import csv
import io
import json
import lzma
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent


def main():
    s09 = json.loads((BASE / "s02609.json").read_text(encoding="utf-8"))["body"]["submission"]
    arts09 = {a["path"]: a["content"] for a in s09["artifacts"]}
    inp_rows = list(csv.DictReader(io.StringIO(arts09["inputs2037.tsv"])))
    assert len(inp_rows) == 118

    curves = {}
    for row in inp_rows:
        curves[int(row["curve"])] = (int(row["r"]), int(row["lam"]))
    assert len(curves) == 20

    # Decode S-02817 (T-2219) 8-salt pack as pure data
    s17 = json.loads((BASE / "s02817.json").read_text(encoding="utf-8"))["body"]["submission"]
    arts17 = {a["path"]: a["content"] for a in s17["artifacts"]}
    raw17 = lzma.decompress(base64.b85decode("".join(arts17["data_pack_2219.b64"].split())))
    assert raw17[:8] == b"T2219D1\0" and len(raw17) == 8 + 400 * 8 * 4

    # 1. Build validation job file: 118 T-2037 start0 rows + 20 S-02817 spot-checks
    val_jobs = HERE / "jobs_val.tsv"
    Js = [8, 16, 32, 64]
    bases = {8: 3040, 16: 3140, 32: 3240, 64: 3340}
    salts_2219 = [int.from_bytes(f"SALT_{s}".encode(), "big") for s in range(223, 231)]
    spot_specs = [(i, i % 8) for i in range(0, 400, 20)]  # 20 spot checks across all J & curves

    with val_jobs.open("w", encoding="utf-8") as f:
        for i, row in enumerate(inp_rows):
            f.write(f"{i}\t{row['curve']}\t{row['J']}\t{row['table']}\t{row['r']}\t{row['lam']}\t5354415254\n")
        for k, (ti, si) in enumerate(spot_specs):
            J = Js[ti // 100]
            c = (ti % 100) // 5
            kk = ti % 5
            tab = bases[J] + 5 * c + kk
            r, lam = curves[c]
            f.write(f"{1000 + k}\t{c}\t{J}\t{tab}\t{r}\t{lam}\t{salts_2219[si]:x}\n")

    val_out = HERE / "out_val.tsv"
    subprocess.run(["nice", "-n", "15", str(HERE / "t2265_engine"), str(val_jobs), "3", str(val_out)], check=True)

    # Check 708/708 T-2037 checkpoints + 20/20 S-02817 spot-checks
    chk_ok = 0
    spot_ok = 0
    with val_out.open("r", encoding="utf-8") as f:
        for line in f:
            parts = [int(x) for x in line.strip().split("\t")]
            jid = parts[0]
            l2_200k, e_200k, l2_4m, e_4m, l2_16m, e_16m, detp = parts[1:8]
            if jid < 1000:
                row = inp_rows[jid]
                expected = [
                    int(row["shipped_lag2_200k"]), int(row["shipped_esc_200k"]),
                    int(row["shipped_lag2_4m"]), int(row["shipped_esc_4m"]),
                    int(row["shipped_lag2_16m"]), int(row["shipped_esc_16m"]),
                ]
                got = [l2_200k, e_200k, l2_4m, e_4m, l2_16m, e_16m]
                for a, b in zip(got, expected):
                    assert a == b, f"T-2037 mismatch at {jid}: got {got} != {expected}"
                    chk_ok += 1
            else:
                ti, si = spot_specs[jid - 1000]
                off = 8 + (ti * 8 + si) * 4
                exp_l2 = int.from_bytes(raw17[off:off + 3], "little")
                exp_p = raw17[off + 3]
                assert l2_16m == exp_l2 and detp == exp_p, f"S-02817 spot mismatch at {(ti, si)}: got {(l2_16m, detp)} != {(exp_l2, exp_p)}"
                spot_ok += 1
    assert chk_ok == 708 and spot_ok == 20
    print(f"VALIDATION PASSED: {chk_ok}/708 T-2037 checkpoints + {spot_ok}/20 S-02817 spot-checks exact match!")

    # 2. Run 1,600 fresh primary runs: 400 specs (blocks 3040..3439) x 4 new salts 243..246
    salts_new = [int.from_bytes(f"SALT_{s}".encode(), "big") for s in range(243, 247)]
    prim_jobs = HERE / "jobs_primary.tsv"
    with prim_jobs.open("w", encoding="utf-8") as f:
        jid = 0
        for ti in range(400):
            J = Js[ti // 100]
            c = (ti % 100) // 5
            kk = ti % 5
            tab = bases[J] + 5 * c + kk
            r, lam = curves[c]
            for s_hex in salts_new:
                f.write(f"{jid}\t{c}\t{J}\t{tab}\t{r}\t{lam}\t{s_hex:x}\n")
                jid += 1

    prim_out = HERE / "out_primary.tsv"
    subprocess.run(["nice", "-n", "15", str(HERE / "t2265_engine"), str(prim_jobs), "3", str(prim_out)], check=True)

    new_rows = [None] * 1600
    with prim_out.open("r", encoding="utf-8") as f:
        for line in f:
            parts = [int(x) for x in line.strip().split("\t")]
            jid, l2_16m, detp = parts[0], parts[5], parts[7]
            new_rows[jid] = (l2_16m, detp)
    assert all(x is not None for x in new_rows)

    # 3. Pack complete 12-salt binary archive: b'T2265D1\0' + 400 tables x 12 salts x (3-byte LE l2, 1-byte detP)
    # Salts 0..7 are verbatim S-02817 (223..230), salts 8..11 are fresh T-2265 (243..246)
    buf = bytearray(b"T2265D1\0")
    for ti in range(400):
        off17 = 8 + ti * 8 * 4
        buf.extend(raw17[off17:off17 + 8 * 4])
        for si in range(4):
            l2, dp = new_rows[ti * 4 + si]
            buf.extend(l2.to_bytes(3, "little"))
            buf.append(dp & 0xFF)
    assert len(buf) == 8 + 400 * 12 * 4

    comp = lzma.compress(bytes(buf), preset=9)
    b85 = base64.b85encode(comp).decode("ascii")
    lines = [b85[i:i + 100] for i in range(0, len(b85), 100)]
    out_p = HERE / "data_pack_2265.b85"
    out_p.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Packed data_pack_2265.b85: raw={len(buf)} -> lzma={len(comp)} -> b85={out_p.stat().st_size} bytes")


if __name__ == "__main__":
    main()
