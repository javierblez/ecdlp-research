import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B33F_2

/-- Universal `j = 0` Cubic & Sextic Characters `χ_3(x) = x^(2*m)`, `χ_6(x) = x^m` (`p - 1 = 6*m`),
    Exact 3/6-Root Partition & Sextic-Twist Isomorphism Invariant Theorem over ANY `Field F`. -/
theorem j0_cubic_sextic_character_and_twists {F : Type*} [Field F]
    (m : ℕ) (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    (hflt : ∀ x : F, x ≠ 0 → x ^ (6 * m) = 1) :
    let chi3 : F → F := fun x => x ^ (2 * m)
    let chi6 : F → F := fun x => x ^ m
    (∀ x y : F, chi3 (x * y) = chi3 x * chi3 y ∧ chi6 (x * y) = chi6 x * chi6 y) ∧
    (∀ c : F, c ≠ 0 → chi3 (c ^ 3) = 1 ∧ chi6 (c ^ 6) = 1) ∧
    (∀ x : F, x ≠ 0 → chi3 x = 1 ∨ chi3 x = ω ∨ chi3 x = ω ^ 2) ∧
    (∀ x : F, x ≠ 0 →
      chi6 x = 1 ∨ chi6 x = -1 ∨ chi6 x = ω ∨ chi6 x = -ω ∨ chi6 x = ω ^ 2 ∨ chi6 x = -ω ^ 2) ∧
    (∀ b t x y : F, t ≠ 0 → y ^ 2 = x ^ 3 + b →
      (t ^ 3 * y) ^ 2 = (t ^ 2 * x) ^ 3 + t ^ 6 * b ∧ chi6 (t ^ 6 * b) = chi6 b) := by
  dsimp only
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = (ω - 1) * 0 + 1 := by rw [hω]
      _ = 1 := by ring
  have hcube_fac : ∀ z : F, z ^ 3 - 1 = (z - 1) * (z - ω) * (z - ω ^ 2) := by
    intro z; symm
    calc (z - 1) * (z - ω) * (z - ω ^ 2)
        = z ^ 3 - (ω ^ 2 + ω + 1) * z ^ 2 + (ω ^ 2 + ω + 1) * ω * z - ω ^ 3 := by ring
      _ = z ^ 3 - 0 * z ^ 2 + 0 * ω * z - 1 := by rw [hω, hω3]
      _ = z ^ 3 - 1 := by ring
  have hchi3_eq : ∀ x : F, x ≠ 0 → x ^ (2 * m) = 1 ∨ x ^ (2 * m) = ω ∨ x ^ (2 * m) = ω ^ 2 := by
    intro x hx
    have h3 : (x ^ (2 * m)) ^ 3 - 1 = 0 := by
      rw [← pow_mul, show 2 * m * 3 = 6 * m by ring, hflt x hx, sub_self]
    rw [hcube_fac] at h3
    rcases mul_eq_zero.mp h3 with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
  refine ⟨fun x y => ⟨mul_pow x y (2 * m), mul_pow x y m⟩, ?_, hchi3_eq, ?_, ?_⟩
  · intro c hc
    constructor
    · rw [← pow_mul, show 3 * (2 * m) = 6 * m by ring, hflt c hc]
    · rw [← pow_mul, hflt c hc]
  · intro x hx
    have hsq : (x ^ m) ^ 2 = x ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
    rcases hchi3_eq x hx with h1 | h2 | h3
    · have hf : (x ^ m - 1) * (x ^ m + 1) = 0 := by
        calc (x ^ m - 1) * (x ^ m + 1) = (x ^ m) ^ 2 - 1 := by ring
          _ = x ^ (2 * m) - 1 := by rw [hsq]
          _ = 1 - 1 := by rw [h1]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hf with ha | hb
      · exact Or.inl (sub_eq_zero.mp ha)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left hb))
    · have hω4 : (ω ^ 2) ^ 2 = ω := by
        calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
          _ = 1 * ω := by rw [hω3]
          _ = ω := by ring
      have hf : (x ^ m - ω ^ 2) * (x ^ m + ω ^ 2) = 0 := by
        calc (x ^ m - ω ^ 2) * (x ^ m + ω ^ 2) = (x ^ m) ^ 2 - (ω ^ 2) ^ 2 := by ring
          _ = x ^ (2 * m) - ω := by rw [hsq, hω4]
          _ = ω - ω := by rw [h2]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hf with ha | hb
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp ha)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb)))))
    · have hf : (x ^ m - ω) * (x ^ m + ω) = 0 := by
        calc (x ^ m - ω) * (x ^ m + ω) = (x ^ m) ^ 2 - ω ^ 2 := by ring
          _ = x ^ (2 * m) - ω ^ 2 := by rw [hsq]
          _ = ω ^ 2 - ω ^ 2 := by rw [h3]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hf with ha | hb
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp ha)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left hb))))
  · intro b t x y ht hon
    constructor
    · calc (t ^ 3 * y) ^ 2 = t ^ 6 * y ^ 2 := by ring
        _ = t ^ 6 * (x ^ 3 + b) := by rw [hon]
        _ = (t ^ 2 * x) ^ 3 + t ^ 6 * b := by ring
    · rw [mul_pow, ← pow_mul, hflt t ht, one_mul]

end B33F_2
