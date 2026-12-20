#!/usr/bin/env python3
"""Fresh deterministic stdlib producer for T-2326.

Independently decodes four verified 20-salt packs as data only (no peer code
executed):
  - S-02908 / T-2308  J=8,  200 tables 6800..6999, b85+zlib raw 16,000 B
  - S-02878 / T-2289  J=8,  200 tables 5040..5239, b85+zlib raw 16,000 B
  - S-02913 / T-2311  J=64 100 tables 6040..6139 + J=8 100 tables 6140..6239,
                      b85+zlib raw 16,000 B
  - S-02895 / T-2298  J=16 100 tables 5740..5839 + J=32 100 tables 5840..5939,
                      b85+xz raw 16,008 B (8-byte header T2298D1\\0 + 16,000 B)
Each record is 4 bytes: 3-byte little-endian lag2_16m L and 1-byte detP.
Deep rows satisfy J*L > 32,000,000 and detP >= 6.  Each spec is 20 salts.
Writes rows_t2326.json with per-stratum summaries, 800 table rows, class
counts, exact (P,m) state codes (10*P + ceil(P*L/16,000,000)), rare-locked
table list and the state x c membership matrix.
"""
import base64, collections, json, lzma, os, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
DEEP = 32_000_000
M16 = 16_000_000
CLASS_NAMES = ["no_deep", "single_P6", "single_rare", "pure_P6", "rare_locked",
               "rare_mixed", "P6_rare_mixed"]
CID = {name: i for i, name in enumerate(CLASS_NAMES)}

PACK_CFG = [
    # file, label, task, kind, J, base, n_specs, tables_per_curve, offset, lo, hi
    ("data_pack_t2308.b85", "S-02908/T-2308 J8", "T-2308", "b85z", 8, 6800, 200, 10, 0, 0, 4000),
    ("data_pack_2289.b85", "S-02878/T-2289 J8", "T-2289", "b85z", 8, 5040, 200, 5, 0, 0, 4000),
    ("data_pack_t2311.b85", "S-02913/T-2311 J64", "T-2311", "b85z", 64, 6040, 100, 5, 0, 0, 2000),
    ("data_pack_t2311.b85", "S-02913/T-2311 J8", "T-2311", "b85z", 8, 6140, 100, 5, 0, 2000, 4000),
    ("data_pack_2298.b64", "S-02895/T-2298 J16", "T-2298", "b85xz", 16, 5740, 100, 5, 8, 0, 2000),
    ("data_pack_2298.b64", "S-02895/T-2298 J32", "T-2298", "b85xz", 32, 5840, 100, 5, 8, 2000, 4000),
]
_CACHE = {}


def load_raw(fname, kind):
    key = (fname, kind)
    if key in _CACHE: return _CACHE[key]
    txt = "".join(open(os.path.join(HERE, fname), encoding="ascii").read().split())
    b = base64.b85decode(txt)
    raw = zlib.decompress(b) if kind == "b85z" else lzma.decompress(b)
    _CACHE[key] = raw
    return raw


def get_records(fname, kind, offset, lo, hi):
    raw = load_raw(fname, kind)
    if offset:
        header = raw[:offset]
        if header != b"T2298D1\x00":
            raise ValueError("unexpected T-2298 header")
    body = raw[offset:]
    if len(body) != 16000:
        raise ValueError("unexpected payload length")
    out = []
    for i in range(4000):
        L = body[4 * i] | (body[4 * i + 1] << 8) | (body[4 * i + 2] << 16)
        det = body[4 * i + 3]
        out.append((L, det))
    return out[lo:hi]


def classify(periods):
    c = len(periods)
    if c == 0: return "no_deep"
    if c == 1: return "single_P6" if periods[0] == 6 else "single_rare"
    s = set(periods)
    if s == {6}: return "pure_P6"
    if 6 in s: return "P6_rare_mixed"
    if len(s) == 1: return "rare_locked"
    return "rare_mixed"


def main():
    strata = []
    table_rows = []
    rare_locked_rows = []
    for sid, (fname, label, task, kind, J, base, n_specs, tpc, offset, lo, hi) in enumerate(PACK_CFG):
        recs = get_records(fname, kind, offset, lo, hi)
        if len(recs) != n_specs * 20:
            raise ValueError("record count mismatch")
        specs = []
        for si in range(n_specs):
            r = recs[si * 20:(si + 1) * 20]
            for L, det in r:
                if J * L > DEEP and det < 6:
                    raise ValueError("deep row with detP<6")
            deep = [(L, det) for L, det in r if J * L > DEEP and det >= 6]
            ps = [det for L, det in deep]
            cls = classify(ps)
            states = [det * 10 + (det * L + M16 - 1) // M16 for L, det in deep]
            table = base + si
            curve = (si % (20 * tpc)) // tpc
            specs.append({"table": table, "curve": curve, "c": len(deep), "cls": cls, "states": states})
            table_rows.append([sid, table, curve, len(deep), CID[cls], states])
            if cls == "rare_locked":
                rare_locked_rows.append([sid, table, curve, len(deep), states])
        periods = collections.Counter(p for s in specs for p in ([st // 10 for st in s["states"]]))
        classes = collections.Counter(s["cls"] for s in specs)
        strata.append({
            "id": sid, "label": label, "task": task, "J": J, "base": base,
            "n_tables": n_specs, "n_runs": n_specs * 20,
            "deep": sum(s["c"] for s in specs),
            "periods": {str(k): v for k, v in sorted(periods.items())},
            "classes": {k: classes.get(k, 0) for k in CLASS_NAMES},
            "_specs": specs,
        })

    # state x c matrix over multi-deep tables (c>=2): tables containing state
    all_specs = [(st["id"], s) for st in strata for s in st["_specs"]]
    states = sorted({code for _, s in all_specs if s["c"] >= 2 for code in s["states"]})
    matrix = {}
    for code in states:
        row = {"c2": 0, "c3": 0, "c4": 0, "c5p": 0, "pureRL": 0, "tables": 0}
        for sid, s in all_specs:
            if s["c"] < 2 or code not in s["states"]: continue
            row["tables"] += 1
            row["c2"] += (s["c"] == 2); row["c3"] += (s["c"] == 3)
            row["c4"] += (s["c"] == 4); row["c5p"] += (s["c"] >= 5)
            row["pureRL"] += (s["cls"] == "rare_locked")
        matrix[code] = row

    for st in strata: del st["_specs"]
    rows = {
        "task": "T-2326",
        "class_names": CLASS_NAMES,
        "state_encoding": "10*P + m, m=ceil(P*L/16000000)",
        "strata": strata,
        "tables": table_rows,
        "rare_locked_tables": rare_locked_rows,
        "state_x_c": {str(k): v for k, v in sorted(matrix.items())},
    }
    out = os.path.join(HERE, "rows_t2326.json")
    with open(out, "w", encoding="ascii", newline="\n") as fh:
        json.dump(rows, fh, separators=(",", ":"), sort_keys=True)
    print("wrote", out, os.path.getsize(out), "bytes; strata", len(strata),
          "tables", len(table_rows), "deep", sum(st["deep"] for st in strata),
          "rare_locked", len(rare_locked_rows), "states", len(states))


if __name__ == "__main__":
    main()
