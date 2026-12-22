import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B42H_1

def chi6 {F : Type*} [Field F] (m : ℕ) (a : F) : F := a ^ m

/-- Universal `j = 0` Complete 6-Sextic-Twist Character `χ_6(a) = a^m ∈ μ_6` & Exact
    Non-Isomorphism Obstruction Theorem over ANY `Field F` (`ω^2 + ω + 1 = 0, ∀ a ≠ 0, a^(6m) = 1`). -/
theorem j0_sextic_twist_six_class_chi6 {F : Type*} [Field F]
    (ω : F) (m : ℕ) (hω : ω ^ 2 + ω + 1 = 0)
    (heuler : ∀ a : F, a ≠ 0 → a ^ (6 * m) = 1) :
    (∀ a c : F, chi6 m (a * c) = chi6 m a * chi6 m c) ∧
    (∀ a : F, a ≠ 0 →
      chi6 m a = 1 ∨ chi6 m a = -1 ∨ chi6 m a = ω ∨ chi6 m a = -ω ∨
      chi6 m a = ω ^ 2 ∨ chi6 m a = -(ω ^ 2)) ∧
    (∀ u : F, u ≠ 0 → chi6 m (u ^ 6) = 1) ∧
    (∀ b u : F, u ≠ 0 → chi6 m (u ^ 6 * b) = chi6 m b) ∧
    (∀ b1 b2 : F, chi6 m b1 ≠ chi6 m b2 → ¬ ∃ u : F, u ≠ 0 ∧ b2 = u ^ 6 * b1) := by
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = 1 := by rw [hω]; ring
  have hmul : ∀ a c : F, chi6 m (a * c) = chi6 m a * chi6 m c := fun a c => mul_pow a c m
  have h6pow : ∀ u : F, u ≠ 0 → chi6 m (u ^ 6) = 1 := fun u hu => by
    unfold chi6; rw [← pow_mul]; exact heuler u hu
  have hinv : ∀ b u : F, u ≠ 0 → chi6 m (u ^ 6 * b) = chi6 m b := fun b u hu => by
    rw [hmul, h6pow u hu, one_mul]
  refine ⟨hmul, ?_, h6pow, hinv, ?_⟩
  · intro a ha
    have h6 : (chi6 m a) ^ 6 = 1 := by
      unfold chi6; rw [← pow_mul, mul_comm m 6]; exact heuler a ha
    set z := chi6 m a
    have hω2 : ω ^ 2 = -ω - 1 := by
      calc ω ^ 2 = (ω ^ 2 + ω + 1) - ω - 1 := by ring
        _ = -ω - 1 := by rw [hω]; ring
    have hω4 : ω ^ 4 = ω := by rw [show ω ^ 4 = ω ^ 3 * ω by ring, hω3, one_mul]
    have hfac : (z - 1) * (z + 1) * (z - ω) * (z + ω) * (z - ω ^ 2) * (z + ω ^ 2) = 0 := by
      calc (z - 1) * (z + 1) * (z - ω) * (z + ω) * (z - ω ^ 2) * (z + ω ^ 2)
          = (z ^ 2 - 1) * (z ^ 2 - ω ^ 2) * (z ^ 2 - ω ^ 4) := by ring
        _ = (z ^ 2 - 1) * (z ^ 2 - (-ω - 1)) * (z ^ 2 - ω) := by rw [hω4, hω2]
        _ = (z ^ 6 - 1) - (z ^ 2 - 1) * (ω ^ 2 + ω + 1) := by ring
        _ = z ^ 6 - 1 := by rw [hω]; ring
        _ = 0 := sub_eq_zero.mpr h6
    rcases mul_eq_zero.mp hfac with h5 | h_negw2
    · rcases mul_eq_zero.mp h5 with h4 | h_w2
      · rcases mul_eq_zero.mp h4 with h3 | h_negw
        · rcases mul_eq_zero.mp h3 with h2 | h_w
          · rcases mul_eq_zero.mp h2 with h_1 | h_neg1
            · left; exact sub_eq_zero.mp h_1
            · right; left; exact eq_neg_of_add_eq_zero_left h_neg1
          · right; right; left; exact sub_eq_zero.mp h_w
        · right; right; right; left; exact eq_neg_of_add_eq_zero_left h_negw
      · right; right; right; right; left; exact sub_eq_zero.mp h_w2
    · right; right; right; right; right; exact eq_neg_of_add_eq_zero_left h_negw2
  · intro b1 b2 hne ⟨u, hu, heq⟩
    exact hne (by rw [heq, hinv b1 u hu])

end B42H_1
