import Mathlib.Tactic.NormNum

namespace B23A_2

def u381 : ℤ := -0xd201000000010000
def p381 : ℤ := ((u381 - 1) ^ 2 * (u381 ^ 4 - u381 ^ 2 + 1)) / 3 + u381
def A1Prime : ℤ := 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
def B1Prime : ℤ := 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
def y2E1Prime : ℤ := 0x4474c105d91d0a8bb9dd516143e60c5995c6c3e5b97399f8924944306fd8ecb452422ecd6376293dfd7d5417848c2c1

/-- Machine-checked IETF RFC 9380 Section 8.8.1 `BLS12-381 G1` 11-isogeny auxiliary curve
    `E'_1 : y^2 = x^3 + A'_1*x + B'_1` over `p_BLS12-381`:
    `0 < A'_1, B'_1 < p_381` (so `j(E'_1) ∉ {0, 1728}`), non-singular discriminant mod `p_381`,
    and concrete point `(2, y2)` on `E'_1`. -/
theorem rfc9380_bls12381_g1_e1prime_cert :
    (0 < A1Prime ∧ A1Prime < p381) ∧
    (0 < B1Prime ∧ B1Prime < p381) ∧
    (4 * A1Prime ^ 3 + 27 * B1Prime ^ 2) % p381 ≠ 0 ∧
    (y2E1Prime ^ 2 - (2 ^ 3 + A1Prime * 2 + B1Prime)) % p381 = 0 := by
  unfold p381 u381 A1Prime B1Prime y2E1Prime
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

end B23A_2
