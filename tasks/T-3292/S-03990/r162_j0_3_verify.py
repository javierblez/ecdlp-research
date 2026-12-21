import math

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
t_secp = p_secp + 1 - n_secp
v_secp = math.isqrt((4 * p_secp - t_secp * t_secp) // 3)
assert (-t_secp)**2 + 3 * v_secp**2 == t_secp**2 + 3 * v_secp**2 == 4 * p_secp

u_bls = -0xd201000000010000
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
t_bls = u_bls + 1
v_bls = ((u_bls - 1) * (2 * u_bls * u_bls - 1)) // 3
assert (-t_bls)**2 + 3 * v_bls**2 == t_bls**2 + 3 * v_bls**2 == 4 * p_bls

print("PASS: Quadratic-twist CM norm invariance (-t)^2 + 3*v^2 = t^2 + 3*v^2 = 4*p verified on real secp256k1 & BLS12-381.")
