#!/usr/bin/env python3
"""Deterministic finite check of the ECDLP.R1111.H1 AM-GM MITM barrier."""
import json

MAX = 40
checked = 0
for B in range(MAX + 1):
    for G in range(MAX + 1):
        W2 = (B + G) * (B + G)
        for S1 in range(1, 13):
            for S2 in range(1, 13):
                if B * G >= S1 * S2:
                    assert W2 >= 4 * S1 * S2
                    assert W2 >= 4 * S1 * S2
                    checked += 1
        for S in range(1, 13):
            if B * G >= S * S:
                assert W2 >= 4 * S * S
                assert B + G >= 2 * S

print(json.dumps({"ok": True, "checked_products": checked}))
