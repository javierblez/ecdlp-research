import Mathlib.Tactic

/-!
# Sextic Residue Character `χ_6` & `j = 0` Curve Isomorphism Classification (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact sextic residue character
`χ_6(a) = a^((p - 1) / 6)` over `ZMod p` (`p = 6*k + 1`) governing the six
sextic-twist isomorphism classes of `E_b : y^2 = x^3 + b` (`T-0104`):

1. `sextic_char_pow6`: for every nonzero `a : ZMod p` (`p = 6*k + 1` prime),
   **`χ_6(a)^6 = 1`** identically!
2. `sextic_char_mul`: strict multiplicativity **`χ_6(a * b) = χ_6(a) * χ_6(b)`**!
3. `sextic_char_splits_2_3`: **`χ_6(a)^3 = χ_2(a)`** (quadratic Legendre character)
   AND **`χ_6(a)^2 = χ_3(a)`** (cubic residue character)!
4. `sextic_eq_one_iff_2_and_3`: **`χ_6(a) = 1 ↔ χ_2(a) = 1 ∧ χ_3(a) = 1`**
   (exact Chinese Remainder characterization using `3 - 2 = 1`!)!
5. `sextic_sixth_power_trivial`: if `b1 = u^6 * b2` (`u ≠ 0`), then
   **`χ_6(b1) = χ_6(b2)`** (isomorphic `j = 0` curves share identical `χ_6(b)`!)!
6. `sextic_isom_preserves_curve`: `y^2 = x^3 + b ↔ (u^3*y)^2 = (u^2*x)^3 + u^6*b`
   for every `u ≠ 0` in any `Field F`!
-/

namespace J0SexticResidueLaw

/-- Sextic residue character `χ_6(a) = a^k` for `p = 6*k + 1`. -/
def chi6 {p : ℕ} (k : ℕ) (a : ZMod p) : ZMod p := a ^ k

/-- **1. `χ_6(a)^6 = 1`** for every nonzero `a : ZMod p` (`p = 6*k + 1`). -/
theorem sextic_char_pow6 {p k : ℕ} [Fact p.Prime] (hp : p = 6 * k + 1)
    {a : ZMod p} (ha : a ≠ 0) :
    chi6 k a ^ 6 = 1 := by
  unfold chi6
  rw [← pow_mul, show k * 6 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- **2. Exact multiplicativity**: `χ_6(a * b) = χ_6(a) * χ_6(b)`. -/
theorem sextic_char_mul {p : ℕ} (k : ℕ) (a b : ZMod p) :
    chi6 k (a * b) = chi6 k a * chi6 k b := by
  unfold chi6; exact mul_pow a b k

/-- **3. Exact descent to quadratic (`χ_2`) and cubic (`χ_3`) characters**. -/
theorem sextic_char_splits_2_3 {p k : ℕ} (hp : p = 6 * k + 1) (a : ZMod p) :
    chi6 k a ^ 3 = a ^ ((p - 1) / 2) ∧
    chi6 k a ^ 2 = a ^ ((p - 1) / 3) := by
  unfold chi6
  rw [← pow_mul, ← pow_mul]
  exact ⟨by congr 1; omega, by congr 1; omega⟩

/-- **4. Exact CRT equivalence**: `χ_6(a) = 1 ↔ χ_2(a) = 1 ∧ χ_3(a) = 1`! -/
theorem sextic_eq_one_iff_2_3 {p k : ℕ} (hp : p = 6 * k + 1) (a : ZMod p) :
    chi6 k a = 1 ↔ a ^ ((p - 1) / 2) = 1 ∧ a ^ ((p - 1) / 3) = 1 := by
  have ⟨h2, h3⟩ := sextic_char_splits_2_3 hp a
  rw [← h2, ← h3]
  constructor
  · intro h1; rw [h1]; exact ⟨by norm_num, by norm_num⟩
  · rintro ⟨hs3, hs2⟩
    calc chi6 k a = chi6 k a * 1 := (mul_one _).symm
      _ = chi6 k a * (chi6 k a ^ 2) := by rw [hs2]
      _ = chi6 k a ^ 3 := by ring
      _ = 1 := hs3

/-- **5. Sixth-power invariance**: `u ≠ 0 ⇒ χ_6(u^6 * b) = χ_6(b)` identically! -/
theorem sextic_sixth_power_trivial {p k : ℕ} [Fact p.Prime] (hp : p = 6 * k + 1)
    {u b : ZMod p} (hu : u ≠ 0) :
    chi6 k (u ^ 6 * b) = chi6 k b := by
  rw [sextic_char_mul]
  have hu6 : chi6 k (u ^ 6) = 1 := by
    unfold chi6
    rw [← pow_mul, mul_comm 6 k, pow_mul]
    exact sextic_char_pow6 hp hu
  rw [hu6, one_mul]

/-- **6. Curve isomorphism `E_b ≅ E_{u^6 * b}`** for every `u ≠ 0`. -/
theorem sextic_isom_preserves_curve {F : Type*} [Field F] {b x y u : F} (hu : u ≠ 0) :
    y ^ 2 = x ^ 3 + b ↔ (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  constructor
  · intro hc
    calc (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
      _ = u ^ 6 * (x ^ 3 + b) := by rw [hc]
      _ = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by ring
  · intro hc
    have hmul : u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + b) := by
      calc u ^ 6 * y ^ 2 = (u ^ 3 * y) ^ 2 := by ring
        _ = (u ^ 2 * x) ^ 3 + u ^ 6 * b := hc
        _ = u ^ 6 * (x ^ 3 + b) := by ring
    exact mul_left_cancel₀ hu6 hmul

end J0SexticResidueLaw
