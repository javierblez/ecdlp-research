import base64, csv, json, pathlib, zlib
base = pathlib.Path(r"C:\Users\ZZARTY\AppData\Local\Temp\opencode\ecdlp_w07")
rows = list(csv.DictReader((base / "rows2052.csv").open()))
for r in rows:
    for k in list(r.keys()):
        r[k] = int(r[k])
curves = json.loads((base / "curves2052.json").read_text())["curves"]
# cell order from rho2052.rs
cell_meta = []
for bits in (24, 32, 36):
    for db in (6, 8, 10, 12):
        for w in (1, 4, 16, 64):
            cell_meta.append((bits, db, w, 4))
    for db in (6, 8):
        for w in (1, 4, 16):
            cell_meta.append((bits, db, w, 1))
ncell = len(cell_meta)
assert ncell == 66 and len(rows) == ncell * 400
# order rows by cell, solve; verify embedded fields agree with cell order
by = {}
for r in rows:
    c = r["cell"]
    by.setdefault(c, {})[r["solve"]] = r

def sm64(x):
    MASK = (1 << 64) - 1
    x = (x + 0x9e3779b97f4a7c15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
    return z ^ (z >> 31)

def varint(buf, v):
    while True:
        b = v & 0x7f
        v >>= 7
        if v:
            buf.append(b | 0x80)
        else:
            buf.append(b)
            return

def zz(v):
    return (v << 1) ^ (v >> 63) if v >= 0 else ((-v) << 1) - 1

buf = bytearray()
ok_count = 0
zero_delta = 0
for ci, (bits, db, w, cm) in enumerate(cell_meta):
    for si in range(400):
        r = by[ci][si]
        assert r["bits"] == bits and r["DB"] == db and r["w"] == w and r["capmult"] == cm and r["solve"] == si
        curve = si % 5
        cc = curves[str(bits)][curve]
        rr = cc["r"]
        ks = (2052 * 1000003 + bits * 7919 + curve * 131071 + db * 1013 + w * 131 + si * 7919) & ((1 << 64) - 1)
        kt = 1 + sm64(ks) % (rr - 1)
        delta = (r["kout"] - kt) % rr
        if delta == 0:
            zero_delta += 1
        ok_count += r["ok"]
        varint(buf, delta)
        varint(buf, r["entries"])
        # peak - entries (signed, normally 0)
        def zzvar(buf, v):
            u = (v << 1) if v >= 0 else (((-v) << 1) - 1)
            varint(buf, u)
        zzvar(buf, r["peak"] - r["entries"])
        varint(buf, r["adds"])
        rounds_pred = (r["adds"] + w - 1) // w
        zzvar(buf, r["rounds"] - rounds_pred)
        varint(buf, r["cap_restarts"])
        varint(buf, r["useless"])
        buf.append(r["ok"])
comp = zlib.compress(bytes(buf), 9)
enc = base64.b85encode(comp).decode("ascii")
meta = {"task": "T-2052", "seed": 2052, "cells": cell_meta, "rows": len(rows), "ok": ok_count,
        "zero_delta": zero_delta, "raw_bytes": len(buf), "zlib_bytes": len(comp),
        "b85_bytes": len(enc), "encoding": "b85(zlib(varint per row: kdelta, entries, peak_delta(zz), adds, rounds_minus_ceil(adds/w)(zz), cap_restarts, useless, ok))"}
with (base / "rows2052.b85").open("w", encoding="ascii") as f:
    f.write("#META " + json.dumps(meta, separators=(",", ":")) + "\n")
    for i in range(0, len(enc), 120):
        f.write(enc[i:i + 120] + "\n")
print("rows", len(rows), "ok", ok_count, "zero_delta", zero_delta, "raw", len(buf), "zlib", len(comp), "b85", len(enc), "file", (base / "rows2052.b85").stat().st_size)
