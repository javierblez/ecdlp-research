import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B17H_2

/-- Universal `j = 0` sextic-scaling isomorphism `E_b → E_{b*u^6}`: `(x, y) ↦ (u^2 * x, u^3 * y)`. -/
def scaleIso {F : Type*} [Field F] (u : F) (P : F × F) : F × F :=
  (u ^ 2 * P.1, u ^ 3 * P.2)

/-- Affine chord addition on `j = 0` (`y^2 = x^3 + b`) for `x1 ≠ x2`. -/
def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Affine tangent doubling on `j = 0` (`a = 0`) for `2*y ≠ 0`. -/
def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2) / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Universal `j = 0` sextic-twist isomorphism theorem over ANY field `F` and nonzero `u ≠ 0`:
    1. Exact curve equivalence: `scaleIso u P` lies on `y^2 = x^3 + b*u^6` iff `P` lies on `y^2 = x^3 + b`.
    2. Explicit two-sided inverse `scaleIso u⁻¹` and functoriality `scaleIso v ∘ scaleIso u = scaleIso (v * u)`.
    3. Exact preservation of affine addition (`x1 ≠ x2`), affine doubling (`2*y ≠ 0`), negation,
       and CM `φ(x, y) = (β*x, y)` — proving `E_b` depends up to `F`-isomorphism ONLY on `b mod (F^×)^6`! -/
theorem j0_sextic_scaling_isomorphism {F : Type*} [Field F] (b u v β : F) (hu : u ≠ 0)
    (P Q : F × F) (hxdiff : Q.1 - P.1 ≠ 0) (hy2 : 2 * P.2 ≠ 0) :
    (((scaleIso u P).2 ^ 2 = (scaleIso u P).1 ^ 3 + b * u ^ 6) ↔ (P.2 ^ 2 = P.1 ^ 3 + b)) ∧
    (scaleIso u⁻¹ (scaleIso u P) = P) ∧
    (scaleIso v (scaleIso u P) = scaleIso (v * u) P) ∧
    (scaleIso u (j0Add P Q) = j0Add (scaleIso u P) (scaleIso u Q)) ∧
    (scaleIso u (j0Dbl P) = j0Dbl (scaleIso u P)) ∧
    (scaleIso u (β * P.1, P.2) = (β * (scaleIso u P).1, (scaleIso u P).2)) := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold scaleIso; dsimp only
    constructor
    · intro h
      have hfac : u ^ 6 * (P.2 ^ 2 - (P.1 ^ 3 + b)) = 0 := by
        calc u ^ 6 * (P.2 ^ 2 - (P.1 ^ 3 + b))
            = (u ^ 3 * P.2) ^ 2 - ((u ^ 2 * P.1) ^ 3 + b * u ^ 6) := by ring
          _ = 0 := sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hu6)
    · intro h
      calc (u ^ 3 * P.2) ^ 2 = u ^ 6 * P.2 ^ 2 := by ring
        _ = u ^ 6 * (P.1 ^ 3 + b) := by rw [h]
        _ = (u ^ 2 * P.1) ^ 3 + b * u ^ 6 := by ring
  · unfold scaleIso
    apply Prod.ext
    · calc (u⁻¹) ^ 2 * (u ^ 2 * P.1) = (u⁻¹ * u) ^ 2 * P.1 := by ring
        _ = 1 ^ 2 * P.1 := by rw [inv_mul_cancel₀ hu]
        _ = P.1 := by ring
    · calc (u⁻¹) ^ 3 * (u ^ 3 * P.2) = (u⁻¹ * u) ^ 3 * P.2 := by ring
        _ = 1 ^ 3 * P.2 := by rw [inv_mul_cancel₀ hu]
        _ = P.2 := by ring
  · unfold scaleIso
    apply Prod.ext <;> ring
  · unfold scaleIso j0Add; dsimp only
    have hlam : (u ^ 3 * Q.2 - u ^ 3 * P.2) / (u ^ 2 * Q.1 - u ^ 2 * P.1) =
        u * ((Q.2 - P.2) / (Q.1 - P.1)) := by
      have hnum : u ^ 3 * Q.2 - u ^ 3 * P.2 = u ^ 2 * (u * (Q.2 - P.2)) := by ring
      have hden : u ^ 2 * Q.1 - u ^ 2 * P.1 = u ^ 2 * (Q.1 - P.1) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hu2, mul_div_assoc]
    rw [hlam]
    apply Prod.ext <;> ring
  · unfold scaleIso j0Dbl; dsimp only
    have hlam : 3 * (u ^ 2 * P.1) ^ 2 / (2 * (u ^ 3 * P.2)) =
        u * (3 * P.1 ^ 2 / (2 * P.2)) := by
      have hnum : 3 * (u ^ 2 * P.1) ^ 2 = u ^ 3 * (u * (3 * P.1 ^ 2)) := by ring
      have hden : 2 * (u ^ 3 * P.2) = u ^ 3 * (2 * P.2) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hu3, mul_div_assoc]
    rw [hlam]
    apply Prod.ext <;> ring
  · unfold scaleIso
    apply Prod.ext <;> ring

end B17H_2
