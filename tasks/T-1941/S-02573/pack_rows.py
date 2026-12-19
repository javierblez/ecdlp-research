#!/usr/bin/env python3
"""Fresh packer for T-1941: decode S-02372's published data.b64 as plain text DATA (no peer code
is executed) and repack the 20 curve records and the 13 fields of all 12000 session rows into a
compact columnar binary blob (rows1941.b64) read by verify.py.

Usage: python3 pack_rows.py <path-to-S-02372-data.b64> [out rows1941.b64]
Blob layout (after zlib+base64 decoding):
  magic  b'T1941v1\\0' (8 bytes)
  sha256 of the original data.b64 file (32 bytes, raw)
  u32 ncurves (LE) = 20, then per curve: '<BBQQQQB' = idx, bits, p, r, Px, Py, b  (35 bytes)
  u32 nrows (LE) = 12000
  columnar arrays, each 12000 entries in row order:
    cidx u8, bits u8, s u8, m u8, esc u8, DB u8, nt u8, cens u8, badrel u8  (9 x 12000 bytes)
    J u16 LE x 12000
    adds u32 LE x 12000, dps u32 LE x 12000, nesc u32 LE x 12000
Row order and field order are the original 13 tokens of each data line.
"""
import base64, hashlib, struct, sys, zlib

def decode_text(txt):
    sec = None
    curves, rows = [], []
    n_fields_bad = 0
    n_plant = 0
    for ln in txt.split("\n"):
        if not ln:
            continue
        if ln[0] == "@":
            sec = ln[1:]
            continue
        t = ln.split()
        if sec == "curves":
            assert len(t) == 7
            curves.append([int(x) for x in t])
        elif t[0] == "#":
            assert t[1] == "planted" and len(t) == 4 + 16
            n_plant += 1
        else:
            if len(t) != 13:
                n_fields_bad += 1
            rows.append([int(x) for x in t])
    return curves, rows, n_plant, n_fields_bad

def main():
    src = sys.argv[1]
    dst = sys.argv[2] if len(sys.argv) > 2 else "rows1941.b64"
    raw = open(src, "rb").read()
    txt = zlib.decompress(base64.b64decode(raw)).decode("utf-8")
    curves, rows, n_plant, n_bad = decode_text(txt)
    assert len(curves) == 20 and len(rows) == 12000 and n_plant == 300 and n_bad == 0, (len(curves), len(rows), n_plant, n_bad)
    out = bytearray()
    out += b"T1941v1\x00"
    out += hashlib.sha256(raw).digest()
    out += struct.pack("<I", len(curves))
    for c in curves:
        out += struct.pack("<BBQQQQB", *c)
    out += struct.pack("<I", len(rows))
    cols = [[r[i] for r in rows] for i in range(13)]
    # byte columns in the documented order: cidx, bits, s, m, esc, DB, nt, cens, badrel
    for i in (0, 1, 2, 3, 5, 6, 7, 11, 12):
        assert max(cols[i]) < 256
        out += bytes(cols[i])
    # J as u16, then adds, dps, nesc as u32
    out += b"".join(struct.pack("<H", v) for v in cols[4])
    for i in (8, 9, 10):
        out += b"".join(struct.pack("<I", v) for v in cols[i])
    z = zlib.compress(bytes(out), 9)
    b64 = base64.b64encode(z)
    open(dst, "wb").write(b64 + b"\n")
    print("original data.b64 bytes=%d sha256=%s ; rows=%d curves=%d planted=%d non13=%d ; packed raw=%d zlib=%d b64=%d" % (
        len(raw), hashlib.sha256(raw).hexdigest(), len(rows), len(curves), n_plant, n_bad, len(out), len(z), len(b64) + 1))

if __name__ == "__main__":
    main()
