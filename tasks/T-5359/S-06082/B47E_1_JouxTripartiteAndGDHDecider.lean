import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B47E_1

/-- Joux (ANTS-IV 2000) One-Round Tripartite Bilinear Key Agreement, Exact Non-DDH Residual &
    Gap-Diffie-Hellman (`GDH`) Decision Equivalence over ANY Bilinear Pairing `e : G1 → G2 → GT`. -/
theorem joux_tripartite_and_gdh_ddh_decider
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (G10 : G1) (G20 : G2)
    (hbil : ∀ (u v : ℤ), e (u • G10) (v • G20) = (e G10 G20) ^ (u * v)) :
    (∀ a b c : ℤ,
      (e (b • G10) (c • G20)) ^ a = (e G10 G20) ^ (a * b * c) ∧
      (e (a • G10) (c • G20)) ^ b = (e G10 G20) ^ (a * b * c) ∧
      (e (a • G10) (b • G20)) ^ c = (e G10 G20) ^ (a * b * c)) ∧
    (∀ a b z : ℤ,
      e (z • G10) ((1 : ℤ) • G20) * (e (a • G10) (b • G20))⁻¹ = (e G10 G20) ^ (z - a * b)) ∧
    (∀ r : ℤ, (∀ k : ℤ, (e G10 G20) ^ k = 1 ↔ r ∣ k) →
      ∀ a b z : ℤ, e (z • G10) ((1 : ℤ) • G20) = e (a • G10) (b • G20) ↔ r ∣ (z - a * b)) := by
  have hres : ∀ a b z : ℤ,
      e (z • G10) ((1 : ℤ) • G20) * (e (a • G10) (b • G20))⁻¹ = (e G10 G20) ^ (z - a * b) := by
    intro a b z
    rw [hbil, hbil, ← zpow_neg, ← zpow_add]
    congr 1; ring
  refine ⟨?_, hres, ?_⟩
  · intro a b c
    refine ⟨?_, ?_, ?_⟩
    · rw [hbil, ← zpow_mul]; congr 1; ring
    · rw [hbil, ← zpow_mul]; congr 1; ring
    · rw [hbil, ← zpow_mul]
  · intro r hord a b z
    constructor
    · intro heq
      have h1 : (e G10 G20) ^ (z - a * b) = 1 := by
        rw [← hres a b z, heq, mul_inv_cancel]
      exact (hord (z - a * b)).mp h1
    · intro hdvd
      have h1 : e (z • G10) ((1 : ℤ) • G20) * (e (a • G10) (b • G20))⁻¹ = 1 := by
        rw [hres a b z]; exact (hord (z - a * b)).mpr hdvd
      exact eq_of_mul_inv_eq_one h1

end B47E_1
