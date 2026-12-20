"""Compact deterministic packing for T-2394 EC and exact-DP rows."""
import base64
import lzma
import struct

EC = struct.Struct("<BBHbIIIHIIII B".replace(" ", ""))
DP = struct.Struct("<BBB3BIB")

def pack_ec(rows):
    # Fixed order: 12 curves x (2,4,8) x 1,000 trials. Columnar fields
    # compress better and avoid repeating curve/m/trial/atom/check metadata.
    out = bytearray()
    for name in ("k_hybrid", "k_uniform"):
        deltas = [(row[name] - row["n"]) & 0xFFFFFFFF for row in rows]
        assert max(deltas, default=0) <= 255
        out += bytes(deltas)
    for name in ("adds_hybrid", "adds_uniform"):
        assert max(row[name] for row in rows) < (1 << 24)
        out += bytes(byte for row in rows for byte in
                     (row[name] & 255, (row[name] >> 8) & 255, (row[name] >> 16) & 255))
    for name in ("setup_hybrid", "setup_uniform"):
        out += struct.pack(f"<{len(rows)}H", *(row[name] for row in rows))
    out += bytes(int(row["ok_hybrid"]) | (int(row["ok_uniform"]) << 1) for row in rows)
    return bytes(out)

def planted_secret(curve, m, trial, counts):
    mask = (1 << 64) - 1
    state = (curve["seed"] ^ (0x4D554C544941544F * (m + 1)) ^
             (0x9E3779B97F4A7C15 * (trial + 1))) & mask
    def splitmix(x):
        x = (x + 0x9E3779B97F4A7C15) & mask
        z = x
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9 & mask
        z = (z ^ (z >> 27)) * 0x94D049BB133111EB & mask
        return x, z ^ (z >> 31)
    state, ticket = splitmix(state)
    ticket %= curve["r"]
    cumulative = 0
    for i, count in enumerate(counts):
        cumulative += count
        if ticket < cumulative:
            return i + 1
    state, z = splitmix(state)
    return m + 1 + z % (curve["r"] - m - 1)

def unpack_ec(data, curves, weights):
    rows = []
    count = len(data) // 13
    assert count == 36000 and len(data) == count * 13
    offset = 0
    columns = {}
    for name in ("k_hybrid", "k_uniform"):
        columns[name] = data[offset:offset + count]
        offset += count
    for name in ("adds_hybrid", "adds_uniform"):
        raw = data[offset:offset + 3 * count]
        columns[name] = tuple(raw[3 * i] | (raw[3 * i + 1] << 8) | (raw[3 * i + 2] << 16)
                              for i in range(count))
        offset += 3 * count
    for name in ("setup_hybrid", "setup_uniform"):
        size = 2 * count
        columns[name] = struct.unpack(f"<{count}H", data[offset:offset + size])
        offset += size
    flags = data[offset:]
    for i in range(count):
        cell, trial = divmod(i, 1000)
        curve, mi = divmod(cell, 3)
        m = (2, 4, 8)[mi]
        counts = weights[f"{curve}:{m}"]
        n = planted_secret(curves[curve], m, trial, counts)
        atom = n - 1 if n <= m else -1
        row = {"curve": curve, "m": m, "trial": trial, "atom": atom,
               "checks": atom + 1 if atom >= 0 else m,
               "ok_hybrid": flags[i] & 1, "ok_uniform": (flags[i] >> 1) & 1}
        row["n"] = n
        for name in ("adds_hybrid", "adds_uniform", "setup_hybrid", "setup_uniform"):
            row[name] = columns[name][i]
        row["k_hybrid"] = (n + columns["k_hybrid"][i]) & 0xFFFFFFFF
        row["k_uniform"] = (n + columns["k_uniform"][i]) & 0xFFFFFFFF
        rows.append(row)
    return rows

def pack_dp(rows):
    out = bytearray()
    for r in rows:
        counts = r["counts"] + (0,) * (3 - len(r["counts"]))
        cost_num = int(r["descending_cost"].split("/")[0])
        order_code = sum((v - 1) << (2 * i) for i, v in enumerate(r["adaptive_order_one_based"]))
        out += DP.pack(r["r"], r["m"], int(r["residual"]), *counts,
                       cost_num, order_code)
    return bytes(out)

def unpack_dp(data):
    rows = []
    for r, m, residual, a0, a1, a2, cost_num, order_code in DP.iter_unpack(data):
        counts = (a0, a1, a2)[:m]
        order = tuple(((order_code >> (2 * i)) & 3) + 1 for i in range(m))
        rows.append({"r": r, "m": m, "residual": residual, "counts": counts,
                     "cost_num": cost_num, "order": order})
    return rows

def encode(data):
    return base64.b85encode(lzma.compress(data, preset=9)).decode("ascii")

def decode(text):
    return lzma.decompress(base64.b85decode(text))
