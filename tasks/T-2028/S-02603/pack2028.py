#!/usr/bin/env python3
"""Pack runs2028.txt (T-2028 engine output) into rows2028.b64 (zlib+base64 columnar blob).
Blob layout after decoding:
  magic b'T2014v1\\0'
  u8 ncurves; per curve: '<BQQQQ' idx, r, p, Px, Py (b=1 implicit)
  u16 nplant; per planted entry: '<HBBQ' J, m, s, seed, then 16 xu64 scalars (only first m used)
  u16 nrows; columnar arrays of length nrows:
    9 byte cols: cidx, bits, m, esc, s, openw, cens, ok, badrel
    3 u16 cols: J, dps, entries
    4 u32 cols: adds, capres, nesc, resid
    u64 col: seed
    u64 cols: rec[0..15] (16 x nrows, unused slots zero)
"""
import base64, struct, sys, zlib

def main():
    curves_path = sys.argv[1] if len(sys.argv) > 1 else "curves2028.txt"
    runs_path = sys.argv[2] if len(sys.argv) > 2 else "runs2028.txt"
    out_path = sys.argv[3] if len(sys.argv) > 3 else "rows2028.b64"
    curves = []
    for ln in open(curves_path, encoding="ascii"):
        t = [int(x) for x in ln.split()]
        if len(t) == 6:
            curves.append((t[0], t[1], t[2], t[4], t[5]))
    planted, rows = [], []
    for ln in open(runs_path, encoding="ascii"):
        ln = ln.strip()
        if not ln: continue
        t = ln.split()
        if t[0] == "#p":
            J, m, s = int(t[1]), int(t[2]), int(t[3]); seed = int(t[4]); cnt = int(t[5])
            ns = [int(x) for x in t[6:6 + cnt]]
            assert len(ns) == cnt and cnt == m
            planted.append((J, m, s, seed, ns))
        elif t[0] == "R":
            v = [int(x) for x in t[1:]]
            cidx, bits, J, m, esc, s, seed = v[0:7]
            adds, dps, entries, openw, resid, capres, nesc, cens, ok, badrel = v[7:17]
            rec = v[17:17 + m]
            assert len(rec) == m
            rows.append(dict(cidx=cidx, bits=bits, J=J, m=m, esc=esc, s=s, seed=seed, adds=adds, dps=dps,
                             entries=entries, openw=openw, resid=resid, capres=capres, nesc=nesc, cens=cens, ok=ok, badrel=badrel, rec=rec))
    assert len(curves) == 20 and len(planted) == 900 and len(rows) == 1800, (len(curves), len(planted), len(rows))
    rows.sort(key=lambda r: (r["J"], r["m"], r["s"], r["esc"]))
    planted.sort(key=lambda x: (x[0], x[1], x[2]))
    out = bytearray()
    out += b"T2028v1\x00"
    out += bytes([len(curves)])
    for (idx, r, p, px, py) in curves: out += struct.pack("<BQQQQ", idx, r, p, px, py)
    out += struct.pack("<H", len(planted))
    for (J, m, s, seed, ns) in planted:
        out += struct.pack("<HBBQ", J, m, s, seed)
        out += struct.pack("<16Q", *(ns + [0] * (16 - len(ns))))
    out += struct.pack("<H", len(rows))
    for name in ("cidx", "bits", "m", "esc", "s", "openw"):
        out += bytes(r[name] for r in rows)
    for name in ("cens", "ok", "badrel"):
        out += bytes(r[name] for r in rows)
    for name in ("J", "dps", "entries"):
        out += b"".join(struct.pack("<H", r[name]) for r in rows)
    for name in ("adds", "capres", "nesc", "resid"):
        out += b"".join(struct.pack("<I", r[name]) for r in rows)
    out += b"".join(struct.pack("<Q", r["seed"]) for r in rows)
    for q in range(16):
        out += b"".join(struct.pack("<Q", r["rec"][q] if q < len(r["rec"]) else 0) for r in rows)
    z = zlib.compress(bytes(out), 9)
    b64 = base64.b64encode(z)
    open(out_path, "wb").write(b64 + b"\n")
    print("packed: curves=%d planted=%d rows=%d raw=%d zlib=%d b64=%d" % (len(curves), len(planted), len(rows), len(out), len(z), len(b64) + 1))

if __name__ == "__main__":
    main()
