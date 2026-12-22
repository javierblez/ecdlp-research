import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B37D_1

def psiFrob {F : Type*} [Field F] (σ : F →+* F) (cx cy : F) (P : F × F) : F × F :=
  (cx * σ P.1, cy * σ P.2)

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let s := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := s ^ 2 - P.1 - Q.1
  (x3, s * (P.1 - x3) - P.2)

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let s := (3 * P.1 ^ 2) / (2 * P.2)
  let x3 := s ^ 2 - 2 * P.1
  (x3, s * (P.1 - x3) - P.2)

/-- `j = 0` Sextic-Twist `G_2` Untwist-Frobenius-Twist Endomorphism `ψ(x, y) = (cx*σ x, cy*σ y)`
    Curve Preservation & Exact Affine Addition/Doubling Homomorphism Theorem over ANY `Field F`. -/
theorem j0_sextic_twist_g2_frobenius_homomorphism {F : Type*} [Field F]
    (σ : F →+* F) (cx cy b' : F)
    (h2 : (2 : F) ≠ 0) (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (hrel : cx ^ 3 = cy ^ 2) (htw : cy ^ 2 * σ b' = b') :
    (∀ x y : F, y ^ 2 = x ^ 3 + b' → (cy * σ y) ^ 2 = (cx * σ x) ^ 3 + b') ∧
    (∀ x y : F, psiFrob σ cx cy (x, -y) = ((psiFrob σ cx cy (x, y)).1, -(psiFrob σ cx cy (x, y)).2)) ∧
    (∀ x1 y1 x2 y2 : F, x1 ≠ x2 →
      psiFrob σ cx cy (j0Add (x1, y1) (x2, y2)) =
      j0Add (psiFrob σ cx cy (x1, y1)) (psiFrob σ cx cy (x2, y2))) ∧
    (∀ x1 y1 : F, y1 ≠ 0 →
      psiFrob σ cx cy (j0Dbl (x1, y1)) = j0Dbl (psiFrob σ cx cy (x1, y1))) := by
  have hσ_inj : ∀ a b : F, σ a = σ b → a = b := fun a b hab => by
    by_contra hne
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    have h1 : σ ((a - b) * (a - b)⁻¹) = σ 1 := by rw [mul_inv_cancel₀ hsub]
    rw [map_mul, map_sub, hab, sub_self, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hσ_div : ∀ a b : F, b ≠ 0 → σ (a / b) = σ a / σ b := fun a b hb => by
    have hσb : σ b ≠ 0 := fun h0 => hb (hσ_inj b 0 (by rw [h0, map_zero]))
    rw [eq_div_iff hσb, ← map_mul, div_mul_cancel₀ a hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hon
    have hσy : σ y ^ 2 = σ x ^ 3 + σ b' := by
      have h := congrArg σ hon
      simpa [map_add, map_pow] using h
    calc (cy * σ y) ^ 2 = cy ^ 2 * σ y ^ 2 := by ring
      _ = cy ^ 2 * (σ x ^ 3 + σ b') := by rw [hσy]
      _ = cy ^ 2 * σ x ^ 3 + cy ^ 2 * σ b' := by ring
      _ = cx ^ 3 * σ x ^ 3 + b' := by rw [htw, ← hrel]
      _ = (cx * σ x) ^ 3 + b' := by ring
  · intro x y; unfold psiFrob; dsimp only; rw [map_neg]; apply Prod.ext <;> ring
  · intro x1 y1 x2 y2 hne
    unfold psiFrob j0Add; dsimp only
    have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hσdx : σ x2 - σ x1 ≠ 0 := fun h0 => hne (hσ_inj x1 x2 (sub_eq_zero.mp h0).symm)
    have hslope : σ ((y2 - y1) / (x2 - x1)) = (σ y2 - σ y1) / (σ x2 - σ x1) := by
      rw [hσ_div _ _ hdx, map_sub, map_sub]
    simp only [map_sub, map_mul, map_pow, hslope]
    have hsq : (cy / cx) ^ 2 = cx := by field_simp [hcx]; exact hrel.symm
    have hcx_dy : (cy * σ y2 - cy * σ y1) / (cx * σ x2 - cx * σ x1) =
        (cy / cx) * ((σ y2 - σ y1) / (σ x2 - σ x1)) := by field_simp [hcx, hσdx]
    rw [hcx_dy]
    apply Prod.ext
    · calc cx * (((σ y2 - σ y1) / (σ x2 - σ x1)) ^ 2 - σ x1 - σ x2)
          = cx * ((σ y2 - σ y1) / (σ x2 - σ x1)) ^ 2 - cx * σ x1 - cx * σ x2 := by ring
        _ = (cy / cx) ^ 2 * ((σ y2 - σ y1) / (σ x2 - σ x1)) ^ 2 - cx * σ x1 - cx * σ x2 := by rw [hsq]
        _ = ((cy / cx) * ((σ y2 - σ y1) / (σ x2 - σ x1))) ^ 2 - cx * σ x1 - cx * σ x2 := by ring
    · set m := (σ y2 - σ y1) / (σ x2 - σ x1)
      calc cy * (m * (σ x1 - (m ^ 2 - σ x1 - σ x2)) - σ y1)
          = (cy / cx) * m * (cx * σ x1 - (cx * m ^ 2 - cx * σ x1 - cx * σ x2)) - cy * σ y1 := by
              field_simp [hcx]
        _ = (cy / cx) * m * (cx * σ x1 - ((cy / cx) ^ 2 * m ^ 2 - cx * σ x1 - cx * σ x2)) - cy * σ y1 := by
              rw [hsq]
        _ = (cy / cx) * m * (cx * σ x1 - (((cy / cx) * m) ^ 2 - cx * σ x1 - cx * σ x2)) - cy * σ y1 := by ring
  · intro x1 y1 hy1
    unfold psiFrob j0Dbl; dsimp only
    have h2y : 2 * y1 ≠ 0 := mul_ne_zero h2 hy1
    have hσy : σ y1 ≠ 0 := fun h0 => hy1 (hσ_inj y1 0 (by rw [h0, map_zero]))
    have hσ2 : σ (2 : F) = 2 := by rw [show (2 : F) = 1 + 1 by ring, map_add, map_one]
    have hσ3 : σ (3 : F) = 3 := by rw [show (3 : F) = 1 + 1 + 1 by ring, map_add, map_add, map_one]
    have hslope : σ ((3 * x1 ^ 2) / (2 * y1)) = (3 * σ x1 ^ 2) / (2 * σ y1) := by
      rw [hσ_div _ _ h2y, map_mul, map_mul, map_pow, hσ2, hσ3]
    simp only [map_sub, map_mul, map_pow, hσ2, hslope]
    have hsq : (cy / cx) ^ 2 = cx := by field_simp [hcx]; exact hrel.symm
    have hcx2 : cx ^ 2 / cy = cy / cx := by field_simp [hcx, hcy]; exact hrel
    have hdbl_m : 3 * (cx * σ x1) ^ 2 / (2 * (cy * σ y1)) = (cy / cx) * (3 * σ x1 ^ 2 / (2 * σ y1)) := by
      rw [← hcx2]; field_simp [h2, hσy, hcx, hcy]
    rw [hdbl_m]
    set m := 3 * σ x1 ^ 2 / (2 * σ y1)
    apply Prod.ext
    · calc cx * (m ^ 2 - 2 * σ x1) = cx * m ^ 2 - 2 * (cx * σ x1) := by ring
        _ = (cy / cx) ^ 2 * m ^ 2 - 2 * (cx * σ x1) := by rw [hsq]
        _ = ((cy / cx) * m) ^ 2 - 2 * (cx * σ x1) := by ring
    · calc cy * (m * (σ x1 - (m ^ 2 - 2 * σ x1)) - σ y1)
          = (cy / cx) * m * (cx * σ x1 - (cx * m ^ 2 - 2 * (cx * σ x1))) - cy * σ y1 := by
              field_simp [hcx]
        _ = (cy / cx) * m * (cx * σ x1 - ((cy / cx) ^ 2 * m ^ 2 - 2 * (cx * σ x1))) - cy * σ y1 := by rw [hsq]
        _ = (cy / cx) * m * (cx * σ x1 - (((cy / cx) * m) ^ 2 - 2 * (cx * σ x1))) - cy * σ y1 := by ring

end B37D_1
