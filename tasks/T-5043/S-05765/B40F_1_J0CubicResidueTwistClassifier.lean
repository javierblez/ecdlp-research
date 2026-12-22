import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B40F_1

def chi3 {F : Type*} [Field F] (m : ℕ) (a : F) : F := a ^ m

/-- Universal `j = 0` Cubic-Residue Euler Character `χ_3(a) = a^m` & Exact Cubic-Twist
    Non-Isomorphism Obstruction Theorem over ANY `Field F` (`ω^2 + ω + 1 = 0, ∀ a ≠ 0, a^(3m) = 1`). -/
theorem j0_cubic_residue_twist_classifier {F : Type*} [Field F]
    (ω : F) (m : ℕ) (hω : ω ^ 2 + ω + 1 = 0)
    (heuler : ∀ a : F, a ≠ 0 → a ^ (3 * m) = 1) :
    (∀ a c : F, chi3 m (a * c) = chi3 m a * chi3 m c) ∧
    (∀ a : F, a ≠ 0 → chi3 m a = 1 ∨ chi3 m a = ω ∨ chi3 m a = ω ^ 2) ∧
    (∀ u : F, u ≠ 0 → chi3 m (u ^ 3) = 1) ∧
    (chi3 m (-1 : F) = 1) ∧
    (∀ b u : F, u ≠ 0 → chi3 m (u ^ 3 * b) = chi3 m b) ∧
    (∀ b1 b2 : F, chi3 m b1 ≠ chi3 m b2 → ¬ ∃ u : F, u ≠ 0 ∧ b2 = u ^ 3 * b1) := by
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = 1 := by rw [hω]; ring
  have hmul : ∀ a c : F, chi3 m (a * c) = chi3 m a * chi3 m c := fun a c => mul_pow a c m
  have hcube : ∀ u : F, u ≠ 0 → chi3 m (u ^ 3) = 1 := fun u hu => by
    unfold chi3
    rw [← pow_mul]
    exact heuler u hu
  have hneg1 : chi3 m (-1 : F) = 1 := by
    have h1 : (-1 : F) = (-1 : F) ^ 3 := by ring
    rw [h1]
    exact hcube (-1) (neg_ne_zero.mpr one_ne_zero)
  have hinv : ∀ b u : F, u ≠ 0 → chi3 m (u ^ 3 * b) = chi3 m b := fun b u hu => by
    rw [hmul, hcube u hu, one_mul]
  refine ⟨hmul, ?_, hcube, hneg1, hinv, ?_⟩
  · intro a ha
    have h3 : (chi3 m a) ^ 3 = 1 := by
      unfold chi3
      rw [← pow_mul, mul_comm]
      exact heuler a ha
    have hfac : (chi3 m a - 1) * (chi3 m a - ω) * (chi3 m a - ω ^ 2) = 0 := by
      calc (chi3 m a - 1) * (chi3 m a - ω) * (chi3 m a - ω ^ 2)
          = ((chi3 m a) ^ 3 - 1) - ((chi3 m a) ^ 2 - (chi3 m a) * ω) * (ω ^ 2 + ω + 1) +
            (1 - ω ^ 3) := by ring
        _ = (1 - 1) - ((chi3 m a) ^ 2 - (chi3 m a) * ω) * 0 + (1 - 1) := by rw [h3, hω, hω3]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact Or.inl (sub_eq_zero.mp h1')
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
  · intro b1 b2 hne ⟨u, hu, heq⟩
    apply hne
    rw [heq, hinv b1 u hu]

end B40F_1
