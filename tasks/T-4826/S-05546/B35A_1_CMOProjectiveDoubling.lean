import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B35A_1

/-- Cohen-Miyaji-Ono (ASIACRYPT 1998) homogeneous projective doubling `dbl-1998-cmo`. -/
def cmoDbl {F : Type*} [Field F] (a : F) (P : F × F × F) : F × F × F :=
  let (X, Y, Z) := P
  let w := a * Z ^ 2 + 3 * X ^ 2
  let s := Y * Z
  let B := X * Y * s
  let h := w ^ 2 - 8 * B
  (2 * h * s, w * (4 * B - h) - 8 * Y ^ 2 * s ^ 2, 8 * s ^ 3)

def affDbl {F : Type*} [Field F] (a : F) (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2 + a) / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Cohen-Miyaji-Ono (1998) Projective Short-Weierstrass Doubling Homogeneity, Affine Equivalence
    & Homogeneous Curve Closure Theorem over ANY `Field F` (`2 ≠ 0`). -/
theorem cmo1998_projective_doubling {F : Type*} [Field F]
    (a b X Y Z : F) (h2 : (2 : F) ≠ 0) :
    let (X3, Y3, Z3) := cmoDbl a (X, Y, Z)
    (∀ l : F, cmoDbl a (l * X, l * Y, l * Z) = (l ^ 6 * X3, l ^ 6 * Y3, l ^ 6 * Z3)) ∧
    (Y ≠ 0 → Z ≠ 0 → Z3 ≠ 0 ∧ (X3 / Z3, Y3 / Z3) = affDbl a (X / Z, Y / Z)) ∧
    (Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3 →
      Y3 ^ 2 * Z3 = X3 ^ 3 + a * X3 * Z3 ^ 2 + b * Z3 ^ 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro l
    unfold cmoDbl; dsimp only
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  · intro hY hZ
    unfold cmoDbl affDbl; dsimp only
    have h8 : (8 : F) ≠ 0 := by
      have : (8 : F) = 2 ^ 3 := by ring
      rw [this]; exact pow_ne_zero 3 h2
    have hZ3 : 8 * (Y * Z) ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 (mul_ne_zero hY hZ))
    refine ⟨hZ3, Prod.ext ?_ ?_⟩
    · field_simp [h2, hY, hZ]; ring
    · field_simp [h2, hY, hZ]; ring
  · intro hon
    unfold cmoDbl; dsimp only
    rw [← sub_eq_zero]
    have hsub : Y ^ 2 * Z - (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) = 0 := sub_eq_zero.mpr hon
    calc ( (a * Z ^ 2 + 3 * X ^ 2) * (4 * (X * Y * (Y * Z)) - ((a * Z ^ 2 + 3 * X ^ 2) ^ 2 - 8 * (X * Y * (Y * Z)))) -
           8 * Y ^ 2 * (Y * Z) ^ 2 ) ^ 2 * (8 * (Y * Z) ^ 3) -
         ( (2 * ((a * Z ^ 2 + 3 * X ^ 2) ^ 2 - 8 * (X * Y * (Y * Z))) * (Y * Z)) ^ 3 +
           a * (2 * ((a * Z ^ 2 + 3 * X ^ 2) ^ 2 - 8 * (X * Y * (Y * Z))) * (Y * Z)) * (8 * (Y * Z) ^ 3) ^ 2 +
           b * (8 * (Y * Z) ^ 3) ^ 3 )
        = 512 * Y ^ 9 * Z ^ 6 * (Y ^ 2 * Z - (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)) := by ring
      _ = 512 * Y ^ 9 * Z ^ 6 * 0 := by rw [hsub]
      _ = 0 := by ring

end B35A_1
