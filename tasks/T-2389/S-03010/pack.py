"""Deterministic compact binary packing for T-2389 rows."""
import base64
import gzip
import struct

# Fixed row order: case, model, weight vector, budget. Only non-derived data are stored.
ROW = struct.Struct("<B4BH")
ADAPTIVE = struct.Struct("<H")

def pack_rows(rows):
    return b"".join(ROW.pack(r["cost"], *r["q"], r["success_num"]) for r in rows)

def unpack_rows(data):
    return [(cost, (q0, q1, q2, q3), wins) for cost, q0, q1, q2, q3, wins in ROW.iter_unpack(data)]

def pack_adaptive(rows):
    return b"".join(ADAPTIVE.pack(r["adaptive_num"]) for r in rows)

def unpack_adaptive(data):
    return [values[0] for values in ADAPTIVE.iter_unpack(data)]

def encode(data):
    return base64.b85encode(gzip.compress(data, compresslevel=9, mtime=0)).decode("ascii")

def decode(text):
    return gzip.decompress(base64.b85decode(text))
