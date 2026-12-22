import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B63G_1

open Finset

/-- `Caulk+` (Posen-Kattis 2022) Subtable-Size Preprocessed Lookup Factorization, Zero-Knowledge Blinding,
    Bilinear Pairing Verification Completeness & 2-Challenge Batched RLC Soundness. -/
theorem caulk_plus_subtable_lookup
    {ι F G1 G2 GT : Type*} [DecidableEq ι] [Field F]
    [AddCommGroup G1] [Module F G1] [AddCommGroup G2] [Module F G2] [CommGroup GT]
    (V I : Finset ι) (hI : I ⊆ V) (ω : ι → F) (τ : F)
    (g1 : G1) (g2 : G2) (e : G1 → G2 → GT)
    (hpow : ∀ a b : F, e (a • g1) (b • g2) = e ((a * b) • g1) g2) :
    let Z_V : F := ∏ i ∈ V, (τ - ω i)
    let Z_I : F := ∏ i ∈ I, (τ - ω i)
    let Z_rest : F := ∏ i ∈ V \ I, (τ - ω i)
    (Z_V = Z_I * Z_rest) ∧
    (∀ (C C_I H1 r1 r2 : F), C - C_I = H1 * Z_I → r2 ≠ 0 →
      let C_I' : F := C_I + r1 * Z_I
      let Z_I' : F := r2 * Z_I
      let H1' : F := (H1 - r1) / r2
      let H2' : F := Z_rest / r2
      (C - C_I' = H1' * Z_I' ∧ Z_V = H2' * Z_I') ∧
      (e ((C - C_I') • g1) g2 = e (H1' • g1) (Z_I' • g2) ∧
       e (Z_V • g1) g2 = e (H2' • g1) (Z_I' • g2))) ∧
    (∀ (lhs1 rhs1 lhs2 rhs2 χ1 χ2 : F), χ1 ≠ χ2 →
      (lhs1 - rhs1) + χ1 * (lhs2 - rhs2) = 0 →
      (lhs1 - rhs1) + χ2 * (lhs2 - rhs2) = 0 →
      lhs1 = rhs1 ∧ lhs2 = rhs2) := by
  dsimp only
  set Z_V : F := ∏ i ∈ V, (τ - ω i)
  set Z_I : F := ∏ i ∈ I, (τ - ω i)
  set Z_rest : F := ∏ i ∈ V \ I, (τ - ω i)
  have hfact : Z_V = Z_I * Z_rest := by
    dsimp only [Z_V, Z_I, Z_rest]
    rw [mul_comm, Finset.prod_sdiff hI]
  refine ⟨hfact, ?_, ?_⟩
  · intro C C_I H1 r1 r2 hquot hr2
    have hq1 : C - (C_I + r1 * Z_I) = (H1 - r1) / r2 * (r2 * Z_I) := by
      have h1 : C - (C_I + r1 * Z_I) = (C - C_I) - r1 * Z_I := by ring
      rw [h1, hquot]
      field_simp [hr2]
    have hq2 : Z_V = Z_rest / r2 * (r2 * Z_I) := by
      rw [hfact]
      field_simp [hr2]
    refine ⟨⟨hq1, hq2⟩, ?_, ?_⟩
    · rw [hq1, hpow]
    · rw [hq2, hpow]
  · intro lhs1 rhs1 lhs2 rhs2 χ1 χ2 hne h1 h2
    have hdiff : (χ1 - χ2) * (lhs2 - rhs2) = 0 := by
      calc (χ1 - χ2) * (lhs2 - rhs2)
          = ((lhs1 - rhs1) + χ1 * (lhs2 - rhs2)) - ((lhs1 - rhs1) + χ2 * (lhs2 - rhs2)) := by ring
        _ = 0 := by rw [h1, h2, sub_self]
    have h20 : lhs2 - rhs2 = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have h10 : lhs1 - rhs1 = 0 := by
      calc lhs1 - rhs1 = ((lhs1 - rhs1) + χ1 * (lhs2 - rhs2)) - χ1 * (lhs2 - rhs2) := by ring
        _ = 0 := by rw [h1, h20, mul_zero, sub_self]
    exact ⟨sub_eq_zero.mp h10, sub_eq_zero.mp h20⟩

end B63G_1
