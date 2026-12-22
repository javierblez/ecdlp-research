import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B63H_2

def lattes2 {F : Type*} [Field F] (t : F) : F :=
  t * (t - 8) ^ 3 / (64 * (t + 1) ^ 3)

def lattesSqrt3 {F : Type*} [Field F] (t : F) : F :=
  -(t + 4) ^ 3 / (27 * t ^ 2)

/-- `j = 0` `G_3`-Quotient (`t = x^3 / b`) Lattès Map Miracle Polynomial Factorizations,
    Exact Degree-12 Commutation `L_2 ∘ L_{√-3} = L_{√-3} ∘ L_2` & Degree-9 Tripling Composition `L_{√-3}^2 = L_3`. -/
theorem j0_g3_quotient_lattes_commutation_and_tripling {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∀ t : F, (t + 4) ^ 3 - 27 * t ^ 2 = (t + 1) * (t - 8) ^ 2 ∧
              t * (t - 8) ^ 3 + 256 * (t + 1) ^ 3 = (t + 4) * (t ^ 3 + 228 * t ^ 2 + 48 * t + 64)) ∧
    (∀ t : F, t ≠ 0 → t + 1 ≠ 0 → t - 8 ≠ 0 →
      lattes2 (lattesSqrt3 t) =
        -(t + 4) ^ 3 * (t ^ 3 + 228 * t ^ 2 + 48 * t + 64) ^ 3 /
          (1728 * t ^ 2 * (t + 1) ^ 3 * (t - 8) ^ 6) ∧
      lattesSqrt3 (lattes2 t) =
        -(t + 4) ^ 3 * (t ^ 3 + 228 * t ^ 2 + 48 * t + 64) ^ 3 /
          (1728 * t ^ 2 * (t + 1) ^ 3 * (t - 8) ^ 6) ∧
      lattes2 (lattesSqrt3 t) = lattesSqrt3 (lattes2 t)) ∧
    (∀ t : F, t ≠ 0 → t + 4 ≠ 0 →
      lattesSqrt3 (lattesSqrt3 t) =
        (t ^ 3 - 96 * t ^ 2 + 48 * t + 64) ^ 3 / (729 * t ^ 2 * (t + 4) ^ 6)) := by
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by ring
    rw [this]; exact pow_ne_zero 3 h3
  have h64 : (64 : F) ≠ 0 := by
    have : (64 : F) = 2 ^ 6 := by ring
    rw [this]; exact pow_ne_zero 6 h2
  have h729 : (729 : F) ≠ 0 := by
    have : (729 : F) = 3 ^ 6 := by ring
    rw [this]; exact pow_ne_zero 6 h3
  have h1728 : (1728 : F) ≠ 0 := by
    have : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  refine ⟨fun t => ⟨by ring, by ring⟩, ?_, ?_⟩
  · intro t ht ht1 ht8
    have hLs3_p1 : lattesSqrt3 t + 1 = -((t + 1) * (t - 8) ^ 2) / (27 * t ^ 2) := by
      unfold lattesSqrt3
      field_simp [h27, ht]
      ring
    have h1 : lattes2 (lattesSqrt3 t) =
        -(t + 4) ^ 3 * (t ^ 3 + 228 * t ^ 2 + 48 * t + 64) ^ 3 /
          (1728 * t ^ 2 * (t + 1) ^ 3 * (t - 8) ^ 6) := by
      unfold lattes2
      rw [hLs3_p1]
      unfold lattesSqrt3
      field_simp [h27, h64, h1728, ht, ht1, ht8]
      ring
    have h2_eq : lattesSqrt3 (lattes2 t) =
        -(t + 4) ^ 3 * (t ^ 3 + 228 * t ^ 2 + 48 * t + 64) ^ 3 /
          (1728 * t ^ 2 * (t + 1) ^ 3 * (t - 8) ^ 6) := by
      unfold lattes2 lattesSqrt3
      field_simp [h27, h64, h1728, ht, ht1, ht8]
      ring
    exact ⟨h1, h2_eq, h1.trans h2_eq.symm⟩
  · intro t ht ht4
    unfold lattesSqrt3
    field_simp [h27, h729, ht, ht4]
    ring

end B63H_2
