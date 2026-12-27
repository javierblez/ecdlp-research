import json

def S3(p, a, b, x1, x2, x3):
    return ((x1 - x2) ** 2 * x3 ** 2
            - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
            + (x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p

def main():
    sym = chord = dbl = viol = curves = 0
    # char 2 and 3 included for symmetry/chord; doubling needs 2 != 0.
    # Full (a, b) sweep for p <= 13; deterministic sample for p = 101.
    for p in (2, 3, 5, 7, 11, 13, 101):
        sq = {}
        for y in range(p):
            sq.setdefault(y * y % p, []).append(y)
        ab = [(a, b) for a in range(p) for b in range(p)
              if p <= 13 or (a * 31 + b * 17) % 53 == 0]
        for a, b in ab:
            if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                continue
            curves += 1
            pts = [(x, y) for x in range(p)
                   for y in sq.get((x ** 3 + a * x + b) % p, ())]
            if p <= 13:
                for x1 in range(p):
                    for x2 in range(p):
                        for x3 in range(p):
                            sym += 1
                            if S3(p, a, b, x1, x2, x3) != S3(p, a, b, x2, x1, x3):
                                viol += 1
                            if S3(p, a, b, x1, x2, x3) != S3(p, a, b, x1, x3, x2):
                                viol += 1
            for (x1, y1) in pts:
                for (x2, y2) in pts:
                    if x1 != x2:
                        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
                        x3 = (lam * lam - x1 - x2) % p
                        chord += 1
                        if S3(p, a, b, x1, x2, x3) != 0:
                            viol += 1
                if p != 2 and y1 != 0:
                    lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
                    x2 = (lam * lam - 2 * x1) % p
                    dbl += 1
                    if S3(p, a, b, x1, x1, x2) != 0:
                        viol += 1
    res = {"ok": viol == 0, "curves": curves, "symmetry_triples": sym,
           "chord_pairs": chord, "doublings": dbl, "violations": viol}
    print(json.dumps(res))

if __name__ == "__main__":
    main()
