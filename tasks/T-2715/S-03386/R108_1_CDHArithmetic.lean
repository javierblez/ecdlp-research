import Mathlib

namespace R108_1_CDHArithmetic

/-- Fermat's Little Theorem inversion in the exponent for a CDH oracle over `ZMod r`:
for prime `r` and nonzero `x : ZMod r`, `x * x^(r - 2) = 1`. -/
theorem fermat_inv_in_exponent (r : ℕ) [hp : Fact r.Prime] (x : ZMod r) (hx : x ≠ 0) :
    x * x ^ (r - 2) = 1 := by
  have hr2 : 2 ≤ r := hp.out.two_le
  have h1 : 1 + (r - 2) = r - 1 := by omega
  calc x * x ^ (r - 2) = x ^ 1 * x ^ (r - 2) := by rw [pow_one]
    _ = x ^ (1 + (r - 2)) := by rw [← pow_add]
    _ = x ^ (r - 1) := by rw [h1]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hx

/-- Euler/Legendre criterion square identity in the exponent for odd prime `r`:
`(x ^ ((r - 1) / 2)) ^ 2 = 1` for every nonzero `x : ZMod r`. -/
theorem legendre_square_eq_one (r : ℕ) [hp : Fact r.Prime] (hodd : Odd r)
    (x : ZMod r) (hx : x ≠ 0) :
    (x ^ ((r - 1) / 2)) ^ 2 = 1 := by
  rcases hodd with ⟨k, rfl⟩
  have hdiv : (2 * k + 1 - 1) / 2 * 2 = 2 * k := by omega
  rw [← pow_mul, hdiv]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- Polynomial evaluation soundness via CDH oracle: given an additive group `G` and
`P : G`, if `Q = x • P`, then `a • Q + b • P = (a * x + b) • P`. -/
theorem cdh_affine_step {G : Type*} [AddCommGroup G] (P Q : G) (a b x : ℤ)
    (hQ : Q = x • P) :
    a • Q + b • P = (a * x + b) • P := by
  rw [hQ, smul_smul, ← add_zsmul]

end R108_1_CDHArithmetic
