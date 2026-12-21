import math

p_pallas = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
q_vesta  = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
tP = p_pallas + 1 - q_vesta
tV = q_vesta + 1 - p_pallas
assert tP + tV == 2

remP = 4 * p_pallas - tP * tP
remV = 4 * q_vesta - tV * tV
assert remP % 3 == 0 and remV % 3 == 0
cP = math.isqrt(remP // 3)
cV = math.isqrt(remV // 3)
assert 4 * p_pallas == tP * tP + 3 * cP * cP
assert 4 * q_vesta == tV * tV + 3 * cV * cV
assert 4 * (p_pallas - q_vesta) == 4 * (tP - 1) + 3 * (cP * cP - cV * cV)
print("PASS: Exact Pasta (Pallas & Vesta) D=-3 CM representations and 2-cycle norm-difference coupling verified!")
