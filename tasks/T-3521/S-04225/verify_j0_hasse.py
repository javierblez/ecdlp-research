#!/usr/bin/env python3
"""Check Cornacchia's equation and t^2 <= 4p on secp256k1 and BN254."""

CURVES = {
    "secp256k1": {
        "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
        "n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    },
    "BN254": {
        "p": 21888242871839275222246405745257275088696311157297823662689037894645226208583,
        "n": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
    },
}


def find_y(p, t):
    rhs = 4 * p - t * t
    if rhs < 0 or rhs % 3 != 0:
        return None
    need = rhs // 3
    y = int(need ** 0.5)
    for cand in range(max(0, y - 2), y + 3):
        if cand * cand == need:
            return cand
    # integer square root fallback
    lo, hi = 0, need + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid < need:
            lo = mid + 1
        else:
            hi = mid
    return lo if lo * lo == need else None


def main():
    rows = []
    for name, c in CURVES.items():
        p, n = c["p"], c["n"]
        t = p + 1 - n
        y = find_y(p, t)
        ok = y is not None and 4 * p == t * t + 3 * y * y and t * t <= 4 * p
        rows.append({"curve": name, "t": t, "y": y, "ok": ok})
        print(name, "t", t, "y", y, "ok", ok)
        if not ok:
            raise SystemExit(1)
    print("PASS")


if __name__ == "__main__":
    main()
