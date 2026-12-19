#!/usr/bin/env python3
# T-1980 verifier: ECDLP-SCORING-RULE-R4.6-v1 + worked application to S-02506 (T-1887).
# Fresh stdlib code; no submitted code run. ROWS = published S-02506 report table
# data (mean MITM and negation-rho additions for w=2,4,...); PEAK = published peak
# MITM entries bracketing each crossing. Prints one compact JSON line == EXPECTED.
import json, math, sys
CV = math.sqrt(4 / math.pi - 1)
nm = lambda d, z: int(math.ceil((z * CV / d) ** 2))
ROWS = ("24|153 728 1822 4104 6806 6757 6551 4680|9600 8797 9605 8976 9699 9796 8319 9180;"
        "32|184 1703 7029 19996 45241 72910 93156 113911 112361 68519|64293 62358 68835 66149 61637 50607 63237 61182 60477 61287;"
        "40|279 3860 16645 106244 254090 592316 1068119 1139784 1811823 1953661 1752902 1371580|1006345 933389 836503 805453 873219 814869 853920 820377 780168 833329 971558 802461;"
        "48|377 6022 40671 182125 732469 1726422 6174027 8595425 14143204 25194874 27833935 28726805 27015784 19540180|14130106 12830358 12685872 15108075 13689589 13920664 13608703 14490415 11143128 13486523 12558525 13494025 12838415 13702594")
PEAK = {32: (4368, 8008), 40: (38760, 77520), 48: (735471, 1307504)}
R = {}
for row in ROWS.split(";"):
    b, m, r = row.split("|")
    R[int(b)] = {2 * i + 2: float(a) / float(c) for i, (a, c) in enumerate(zip(m.split(), r.split()))}
W = {}
for b in (32, 40, 48):
    ws = sorted(R[b])
    for w1, w2 in zip(ws, ws[1:]):
        if R[b][w1] < 1 <= R[b][w2]:
            W[b] = w1 + (w2 - w1) * (-math.log(R[b][w1])) / (math.log(R[b][w2]) - math.log(R[b][w1]))
BS = (24, 32, 40, 48)
S, E3, F, CL = {}, {}, {}, {}
for w in (2, 4, 6, 8, 10, 12, 14, 16):
    ys = [math.log2(R[b][w]) for b in BS]
    s = sum((b - 36) * (y - sum(ys) / 4) for b, y in zip(BS, ys)) / 320.0
    res = [y - (sum(ys) / 4 + s * (b - 36)) for b, y in zip(BS, ys)]
    S[w], E3[w] = s, 3 * math.sqrt(sum(q * q for q in res) / 2 / 320.0)
    F[w] = [R[b2][w] / R[b1][w] for b1, b2 in ((24, 32), (32, 40), (40, 48))]
    CL[w] = "robust" if s + E3[w] <= -0.03 else ("marginal" if s + E3[w] < 0 else "unresolved")
MEM = {}
for b in (32, 40, 48):
    w1 = 2 * int(W[b] // 2)
    p1, p2 = PEAK[b]
    MEM[b] = (p1 if w1 == W[b] else p1 * (p2 / p1) ** ((W[b] - w1) / 2.0)) / 1600.0
rd = lambda d, n=4: ",".join(f"{k}:{round(v, n)}" for k, v in sorted(d.items()))
h = [z * CV / math.sqrt(40) * 100 for z in (1.96, 3.0)]
sp = 3 * CV / math.sqrt(40) / math.log(2) / math.sqrt(320)
kR = {40: 0.0148 / 0.0036, 48: 0.0233 / 0.0061}
WS = {40: 13.18 - 11.38, 48: 17.37 - 15.30}
CR = {40: 0.517 / 0.860, 48: 0.514 / 0.900}
OUT = {
    "ok": True, "rule": "ECDLP-SCORING-RULE-R4.6-v1", "cv": round(CV, 6),
    "n95": f"{nm(.01, 1.96)},{nm(.03, 1.96)},{nm(.08, 1.96)}", "n3": f"{nm(.01, 3)},{nm(.03, 3)},{nm(.08, 3)}",
    "wstar": rd(W, 3), "slope": rd(S), "se3": rd(E3), "w2f": ",".join(f"{x:.3f}" for x in F[2]),
    "robust": ",".join(str(w) for w in S if CL[w] == "robust"), "marginal": ",".join(str(w) for w in S if CL[w] == "marginal"),
    "unresolved": ",".join(str(w) for w in S if CL[w] == "unresolved"), "mem": rd(MEM, 1),
    "hw40": f"{h[0]:.2f},{h[1]:.2f},{h[0] * math.sqrt(2):.2f},{h[1] * math.sqrt(2):.2f}",
    "samp3se": f"{sp:.4f},{sp * math.sqrt(2):.4f}", "kred": rd(kR, 2), "wshift": rd(WS, 2), "cratio": rd(CR, 2),
    "verdict": "ACCEPT-RESTRICTED-PROVISIONAL-GROUP-OPS", "flags": "C2;gen0;off1;bit0;el0;cen0",
}
EXPECTED = {
    "ok": True, "rule": "ECDLP-SCORING-RULE-R4.6-v1", "cv": 0.522723, "n95": "10497,1167,165", "n3": "24592,2733,385",
    "wstar": "32:10.917,40:13.175,48:17.373",
    "slope": "2:-0.3879,4:-0.3139,6:-0.2502,8:-0.2117,10:-0.1559,12:-0.1052,14:-0.0328,16:0.0029",
    "se3": "2:0.0582,4:0.0932,6:0.1079,8:0.1749,10:0.1489,12:0.2147,14:0.1403,16:0.1878",
    "w2f": "0.180,0.097,0.096", "robust": "2,4,6,8", "marginal": "10", "unresolved": "12,14,16",
    "mem": "32:3.6,40:36.4,48:682.3", "hw40": "16.20,24.79,22.91,35.07", "samp3se": "0.0200,0.0283",
    "kred": "40:4.11,48:3.82", "wshift": "40:1.8,48:2.07", "cratio": "40:0.6,48:0.57",
    "verdict": "ACCEPT-RESTRICTED-PROVISIONAL-GROUP-OPS", "flags": "C2;gen0;off1;bit0;el0;cen0",
}
if OUT != EXPECTED:
    sys.stderr.write("MISMATCH " + json.dumps({k: [OUT.get(k), EXPECTED.get(k)] for k in set(OUT) | set(EXPECTED) if OUT.get(k) != EXPECTED.get(k)}, sort_keys=True) + "\n")
    sys.exit(1)
print(json.dumps(OUT, sort_keys=True, separators=(",", ":")))
