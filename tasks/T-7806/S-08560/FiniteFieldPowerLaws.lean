import Mathlib

namespace FiniteFieldPowerLaws

/-- Fermat's little theorem in `ZMod p`: every element satisfies `a^p = a`. -/
theorem zmod_pow_card {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) : a ^ p = a :=
  ZMod.pow_card a

/-- For a nonzero element of `ZMod p`, `a^(p-1) = 1`. -/
theorem zmod_pow_card_sub_one {p : ℕ} [hp : Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a ^ (p - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one ha

/-- The inverse-power identity `a * a^(p-2) = 1` for nonzero `a : ZMod p`. -/
theorem zmod_mul_pow_sub_two {p : ℕ} [hp : Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a * a ^ (p - 2) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hsub : p - 2 + 1 = p - 1 := by omega
  calc
    a * a ^ (p - 2) = a ^ (p - 2) * a := by ring
    _ = a ^ (p - 2 + 1) := by rw [pow_succ]
    _ = a ^ (p - 1) := by rw [hsub]
    _ = 1 := ZMod.pow_card_sub_one_eq_one ha

/-- The multiplicative inverse in `ZMod p` is `a^(p-2)` for nonzero `a`. -/
theorem zmod_inv_eq_pow_sub_two {p : ℕ} [hp : Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a⁻¹ = a ^ (p - 2) := by
  have h : a * a ^ (p - 2) = 1 := zmod_mul_pow_sub_two ha
  exact inv_eq_of_mul_eq_one_right h

/-- A nonzero element is fixed by the `p`-th power map after inversion. -/
theorem zmod_inv_pow_card {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) :
    (a⁻¹) ^ p = a⁻¹ :=
  ZMod.pow_card a⁻¹

/-- Exponents of a nonzero element are periodic modulo `p - 1`. -/
theorem zmod_pow_add_mul_card_sub_one {p : ℕ} [hp : Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) (k m : ℕ) :
    a ^ (k + m * (p - 1)) = a ^ k := by
  calc
    a ^ (k + m * (p - 1)) = a ^ k * a ^ (m * (p - 1)) := by rw [pow_add]
    _ = a ^ k * (a ^ (p - 1)) ^ m := by rw [mul_comm m (p - 1), pow_mul]
    _ = a ^ k * 1 ^ m := by rw [ZMod.pow_card_sub_one_eq_one ha]
    _ = a ^ k := by ring

end FiniteFieldPowerLaws
