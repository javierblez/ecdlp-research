#!/usr/bin/env python3
"""Independent stdlib verifier for T-2342. Reads only atlas_t2342.json.lzma.b85.
Reconstructs all 257 primes and 3,011 divisor cells directly from F_p definitions."""
import base64, collections as C, json, lzma, math, os

D = os.path.dirname(os.path.abspath(__file__))
AP = os.path.join(D, "atlas_t2342.json.lzma.b85")


def primes_201_2000():
    n = 2000
    s = bytearray(b"\x01") * (n + 1)
    s[:2] = b"\x00\x00"
    for i in range(2, 46):
        if s[i]:
            s[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(201, n + 1) if s[i]]


def divs(n):
    r = []
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            r.append(d)
            if d * d != n:
                r.append(n // d)
    r.append(n)
    return sorted(r)


def tau(n):
    return sum(1 + (d * d != n) for d in range(1, math.isqrt(n) + 1) if n % d == 0)


def cell(p, A):
    t = 1 if A % 2 == 0 else p - 1
    R = sum(1 for x in range(1, p) if pow(x, A, p) == 1 and pow((x + 1) % p, A, p) == t)
    c = 1 if pow(2, A, p) == t else 0
    e = R - 2 * (A % 3 == 0)
    assert e % 3 == 0
    q = e // 3 - c
    assert q >= 0 and q % 2 == 0
    return "F" if c else ("R" if q // 2 >= 1 else "X")


def main():
    at = json.loads(lzma.decompress(base64.b85decode(open(AP, encoding="ascii").read())).decode())
    ps = primes_201_2000()
    ar = {r["p"]: r for r in at["rows"]}
    assert at["task"] == "T-2342" and at["n_primes"] == 257 and list(ar) == ps
    tot = C.Counter(); hF = C.Counter(); hR = C.Counter(); hS = C.Counter()
    hh = C.Counter(); tr = C.Counter(); ah = C.Counter()
    gM = gS = tm = pr = pf = cells = 0; gl = []; hl = []
    for p in ps:
        ds = divs(p - 1); cells += len(ds)
        cat = {A: cell(p, A) for A in ds}
        F = sorted(A for A in ds if cat[A] == "F")
        R = sorted(A for A in ds if cat[A] == "R")
        S = sorted(F + R)
        tot["F"] += len(F); tot["R"] += len(R); tot["X"] += len(ds) - len(F) - len(R); tot["S"] += len(S)
        assert F
        g = min(F)
        assert F == [B for B in ds if B % g == 0]
        pr += 1
        for A in ds:
            for B in ds:
                if A < B and B % A == 0:
                    ca, cb = cat[A], cat[B]
                    tr[ca + cb] += 1
                    assert not (ca == "F" and cb != "F") and not (ca == "R" and cb == "X")
        h = (p - 1) // g; gl.append(g); hl.append(h)
        tm += (tau(h) == len(F))
        hF[len(F)] += 1; hR[len(R)] += 1; hS[len(S)] += 1; hh[h] += 1
        M = [A for A in S if not any(B != A and A % B == 0 for B in S)]
        ah[len(M)] += 1
        gm = g in M; gs = (g == S[0])
        gM += gm; gS += gs; pf += (not R)
        assert ar[p] == {"p": p, "g": g, "h": h, "tau": tau(h), "fcount": len(F),
                         "rcount": len(R), "F": F, "R": R, "gM": gm, "gS": gs}
    assert cells == 3011 and at["n_cells"] == 3011
    assert dict(hF) == {1: 102, 2: 95, 3: 15, 4: 38, 5: 2, 6: 2, 8: 1, 9: 1, 10: 1}
    assert dict(hR) == {0: 35, 1: 29, 2: 57, 3: 39, 4: 36, 5: 22, 6: 17, 7: 10, 8: 11, 10: 1}
    assert dict(hS) == {2: 31, 3: 32, 4: 62, 5: 30, 6: 34, 7: 21, 8: 23, 9: 16, 10: 5, 12: 2, 13: 1}
    assert dict(hh) == {1: 102, 2: 66, 3: 20, 4: 14, 5: 3, 6: 15, 7: 2, 8: 11, 9: 1, 10: 6,
                        11: 1, 12: 1, 14: 3, 16: 2, 17: 1, 18: 1, 19: 1, 22: 2, 24: 1,
                        31: 1, 36: 1, 48: 1, 62: 1}
    assert dict(hh) == {int(k): v for k, v in at["h_hist"].items()}
    assert tot == C.Counter({"F": 538, "R": 784, "X": 1689, "S": 1322}) and cells == 3011
    assert pr == 257 and min(gl) == 11 and max(gl) == 1996
    assert sum(1 for p, g in zip(ps, gl) if g == p - 1) == 102
    assert min(hl) == 1 and max(hl) == 62 and tm == 257
    assert all(hh[k] == v for k, v in {1: 102, 2: 66, 3: 20, 6: 15, 4: 14, 8: 11, 10: 6}.items())
    exp_tr = {"FF": 469, "RF": 1053, "RR": 651, "XF": 2973, "XR": 3390, "XX": 3158}
    assert all(tr.get(k, 0) == v for k, v in exp_tr.items())
    assert tr.get("FR", 0) == 0 and tr.get("FX", 0) == 0 and tr.get("RX", 0) == 0
    assert sum(tr.values()) == 11694
    assert gM == 76 and 257 - gM == 181 and gS == 52 and pf == 35
    assert dict(ah) == {1: 129, 2: 78, 3: 38, 4: 9, 5: 3}
    out = {
        "task": "T-2342", "outcome": "supports", "ok": True,
        "scope": "uniform independent-unit idealisation only; data-only; no peer code executed; no wall-clock or o(sqrt(r)) claim",
        "primes": 257, "cells": 3011,
        "partition": {"F": 538, "R": 784, "X": 1689, "S": 1322, "sum": 3011, "disjoint_exhaustive": True},
        "filter": {
            "all_principal": True, "principal_count": 257, "closure_fail": 0,
            "g_range": [11, 1996], "g_eq_pm1": 102, "h_range": [1, 62],
            "h_key_counts": {"1": 102, "2": 66, "3": 20, "6": 15, "4": 14, "8": 11, "10": 6},
            "tau_matches": 257,
            "F_hist": {str(k): v for k, v in sorted(hF.items())},
            "R_hist": {str(k): v for k, v in sorted(hR.items())},
            "S_hist": {str(k): v for k, v in sorted(hS.items())},
            "h_hist": {str(k): v for k, v in sorted(hh.items())},
        },
        "transitions": {"FF": 469, "RF": 1053, "RR": 651, "XF": 2973, "XR": 3390, "XX": 3158,
                        "FR": 0, "FX": 0, "RX": 0, "total": 11694},
        "minimal_elements": {"g_in_M": 76, "g_not_in_M": 181, "g_eq_minS": 52,
                             "antichain_size_hist": {str(k): v for k, v in sorted(ah.items())}},
        "pure_forced_primes": 35, "atlas_rows_matched": 257,
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
