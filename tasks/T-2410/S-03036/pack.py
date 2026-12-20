"""Compact exact packing for T-2410 cells."""
import base64
import lzma
import struct
ROW = struct.Struct("<BB3B3BBBHH")

def pack_rows(cells):
    out = bytearray()
    for c in cells:
        counts = c["counts"] + (0,) * (3 - c["m"])
        weights = c["weights"] + (0,) * (3 - c["m"])
        order_code = sum(index << (2 * position) for position, index in enumerate(c["ratio_order"]))
        out += ROW.pack(c["r"], c["m"], *counts, *weights, int(c["residual"]),
                        order_code, c["ratio_cost_num"], c["ratio_cost_den"])
    return bytes(out)

def unpack_rows(data):
    rows = []
    for r, m, a0, a1, a2, w0, w1, w2, residual, order_code, cost_num, cost_den in ROW.iter_unpack(data):
        counts = (a0, a1, a2)[:m]
        weights = (w0, w1, w2)[:m]
        order = tuple((order_code >> (2 * position)) & 3 for position in range(m))
        rows.append({"r": r, "m": m, "counts": counts, "weights": weights,
                     "residual": str(residual), "ratio_order": order,
                     "ratio_cost_num": cost_num, "ratio_cost_den": cost_den})
    return rows

def encode(data):
    return base64.b85encode(lzma.compress(data, preset=9)).decode()

def decode(text):
    return lzma.decompress(base64.b85decode(text))
