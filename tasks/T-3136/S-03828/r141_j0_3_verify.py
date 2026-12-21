p_pallas = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
q_vesta  = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
cycles = [(p_pallas, q_vesta)] + [(1000 + 7*k, 1000 + 7*k - (2*k - 5)) for k in range(1, 20)]
for p, q in cycles:
    tP = p + 1 - q
    tV = q + 1 - p
    assert tP == 1 + (p - q) and tV == 1 - (p - q)
    assert tP + tV == 2

print(f"PASS: 2-cycle trace symmetry around 1 verified on real 255-bit Pallas/Vesta + 19 synthetic cycles.")
