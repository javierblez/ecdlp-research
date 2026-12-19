#!/usr/bin/env python3
"""Pack rows2064.tsv into one artifact. Canonical order (cell, curve, rep) makes the
three index columns implied; kout is stored as its residue against the seed-derived
target, so a correct solve costs one zero byte."""
import base64, json, lzma, os

HERE = "/private/tmp/claude-501/s/340809081069/scratchpad/t2064"
cfg = {c["cell"]: c for c in json.load(open(os.path.join(HERE, "configs2064.json")))}
cur = json.load(open(os.path.join(HERE, "curves2064.json")))

MASK = (1 << 64) - 1
def sm64(x):
    x = (x + 0x9e3779b97f4a7c15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
    return z ^ (z >> 31)

SEED0 = 20641219
def seed_for(c, ic):
    return (SEED0 + c["bits"]*7919 + c["db"]*1013 + c["w"]*131 + c["capmult"]*17
            + ic*104729) & ((1 << 63) - 1)
def ktrue_for(c, ic, rep, r):
    sd = sm64(seed_for(c, ic) ^ (0x9e37 * (rep + 1) & MASK))
    return 1 + sm64(sd ^ 0xabcd1234) % (r - 1)

def varint(buf, v):
    assert v >= 0
    while True:
        b = v & 0x7f; v >>= 7
        buf.append(b | 0x80 if v else b)
        if not v: return
def zz(v): return (v << 1) if v >= 0 else (((-v) << 1) - 1)

rows = []
with open(os.path.join(HERE, "rows2064.tsv")) as f:
    f.readline()
    for line in f:
        t = [int(x) for x in line.split()]
        rows.append(t)
rows.sort(key=lambda t: (t[0], t[1], t[2]))

buf = bytearray(); nok = 0; zero = 0
for t in rows:
    cell, ic, rep, okf, kout, rounds, adds, ent, caprst, useless, degen, solved = t
    c = cfg[cell]; r = cur[str(c["bits"])][ic]["r"]
    kt = ktrue_for(c, ic, rep, r)
    kd = (kout - kt) % r
    if kd == 0: zero += 1
    nok += okf
    varint(buf, kd)
    varint(buf, adds)
    varint(buf, zz(rounds - -(-adds // c["w"])))
    varint(buf, ent)
    varint(buf, caprst)
    varint(buf, useless)
    varint(buf, degen)
    buf.append((1 if okf else 0) | (2 if solved else 0))

comp = lzma.compress(bytes(buf), preset=9)
enc = base64.b85encode(comp).decode("ascii")
meta = {"task": "T-2064", "rows": len(rows), "ok": nok, "zero_kdelta": zero,
        "seed0": SEED0, "raw_bytes": len(buf), "lzma_bytes": len(comp), "b85_bytes": len(enc),
        "order": "cell,curve,rep ascending",
        "encoding": "b85(lzma(varint per row: kdelta, adds, zigzag(rounds - ceil(adds/w)), "
                    "entries, cap_restarts, useless, degen, flags(bit0 ok, bit1 solved)))"}
with open(os.path.join(HERE, "rows2064.lzma.b85"), "w") as f:
    f.write("#META " + json.dumps(meta, separators=(",", ":")) + "\n")
    for i in range(0, len(enc), 120):
        f.write(enc[i:i+120] + "\n")
print(json.dumps(meta, indent=1))
print("file bytes:", os.path.getsize(os.path.join(HERE, "rows2064.lzma.b85")))
