"""Lossless packed representation for T-2402 cofactor solve pairs."""
import base64
import lzma
import struct

MASK = (1 << 64) - 1

def splitmix(x):
    x = (x + 0x9E3779B97F4A7C15) & MASK
    z = x
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9 & MASK
    z = (z ^ (z >> 27)) * 0x94D049BB133111EB & MASK
    return x, z ^ (z >> 31)

def planted(curve, trial):
    state, z = splitmix((curve["seed"] ^ (0x9E3779B97F4A7C15 * (trial + 1))) & MASK)
    return 1 + z % (curve["N"] - 1)

def pack(rows):
    out = bytearray()
    out += bytes(row["x_h"] for row in rows)
    out += struct.pack(f"<{len(rows)}I", *(row["x_r"] for row in rows))
    for name in ("k_ph", "k_full"):
        deltas = [(row[name] - row["n"]) & MASK for row in rows]
        assert max(deltas) <= 255
        out += bytes(deltas)
    for name in ("adds_ph", "adds_full"):
        out += struct.pack(f"<{len(rows)}I", *(row[name] for row in rows))
    for name in ("setup_ph", "setup_full"):
        out += struct.pack(f"<{len(rows)}H", *(row[name] for row in rows))
    out += bytes(row["ok_ph"] | (row["ok_full"] << 1) for row in rows)
    return bytes(out)

def unpack(data, curves):
    count = len(data) // 20
    assert count == 1600 and len(data) == 1200 * 20 + 400 * 20
    offset = 0
    xh = data[:count]; offset = count
    xr = struct.unpack(f"<{count}I", data[offset:offset + 4 * count]); offset += 4 * count
    deltas = {}
    for name in ("k_ph", "k_full"):
        deltas[name] = data[offset:offset + count]
        offset += count
    adds = {}
    for name in ("adds_ph", "adds_full"):
        adds[name] = struct.unpack(f"<{count}I", data[offset:offset + 4 * count])
        offset += 4 * count
    setup = {}
    for name in ("setup_ph", "setup_full"):
        setup[name] = struct.unpack(f"<{count}H", data[offset:offset + 2 * count])
        offset += 2 * count
    flags = data[offset:]
    rows = []
    for i in range(count):
        curve_index, trial = divmod(i, 100)
        n = planted(curves[curve_index], trial)
        row = {"curve": curve_index, "trial": trial, "n": n, "x_h": xh[i], "x_r": xr[i],
               "k_ph": n + deltas["k_ph"][i], "k_full": n + deltas["k_full"][i],
               "adds_ph": adds["adds_ph"][i], "adds_full": adds["adds_full"][i],
               "setup_ph": setup["setup_ph"][i], "setup_full": setup["setup_full"][i],
               "ok_ph": flags[i] & 1, "ok_full": (flags[i] >> 1) & 1}
        rows.append(row)
    return rows

def encode(data):
    return base64.b85encode(lzma.compress(data, preset=9)).decode()

def decode(text):
    return lzma.decompress(base64.b85decode(text))
