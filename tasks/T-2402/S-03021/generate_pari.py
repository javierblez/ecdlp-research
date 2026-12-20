#!/usr/bin/env python3
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from curvegen import is_prime

ROOT = Path(__file__).resolve().parent

def run_cell(bits, h):
    top = h * (1 << bits)
    p0 = top - top // 7
    candidates = []
    p = p0
    for attempt in range(20000):
        if is_prime(p):
            candidates.append((p, 1 + attempt % 23, 1 + attempt % 29))
        p += 1
    source = ROOT / "gp" / f"straight_{bits}_{h}.gp"
    with source.open("w") as out:
        for p, a, b in candidates:
            out.write(f'print("ORDER {p} {a} {b} ",ellsea(ellinit([{a},{b}],{p})));\n')
    result = subprocess.run(["gp", "-q", "-f"], input=source.read_text(), text=True,
                            capture_output=True, check=True)
    valid = []
    for line in result.stdout.splitlines():
        fields = line.split()
        if len(fields) == 5 and fields[0] == "ORDER":
            p, a, b, n = map(int, fields[1:])
            if n % h == 0:
                r = n // h
                if is_prime(r) and r.bit_length() == bits:
                    valid.append((p, a, b, n, r))
    rows = []
    for p, a, b, n, r in valid:
        commands = [f"E=ellinit([{a},{b}],{p});"]
        for x in range(1, 41):
            commands.append(f"ys=ellordinate(E,{x});if(#ys>0,print(\"POINT {x} \",ellorder(E,[{x},ys[1]])));" )
        result = subprocess.run(["gp", "-q", "-f"], input="\n".join(commands) + "\n",
                                text=True, capture_output=True, check=True)
        for line in result.stdout.splitlines():
            fields = line.split()
            if len(fields) == 3 and fields[0] == "POINT":
                x, order = int(fields[1]), int(fields[2])
                if order == n:
                    # Recover the ordinate directly in Python for the certificate.
                    from curvegen import tonelli
                    y = tonelli((x ** 3 + a * x + b) % p, p)
                    index = len(rows)
                    seed = int.from_bytes(hashlib.sha256(f"T-2402|{bits}|{h}|{index}".encode()).digest()[:8], "big")
                    rows.append({"id": f"c{bits}_{h}_{index}", "bits": bits, "index": index,
                                 "h": h, "r": r, "N": n, "p": p, "a": a, "b": b,
                                 "Rx": x, "Ry": y, "seed": seed})
                    break
        if len(rows) == 2:
            break
    if len(rows) != 2:
        raise RuntimeError((bits, h, len(valid), len(rows), result.stderr[-1000:]))
    return rows

def main():
    bits, h = map(int, sys.argv[1:3])
    rows = run_cell(bits, h)
    (ROOT / "gp" / f"curves_{bits}_{h}.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(json.dumps(rows))

if __name__ == "__main__":
    main()
