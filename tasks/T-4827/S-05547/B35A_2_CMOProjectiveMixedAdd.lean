import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B35A_2

/-- Cohen-Miyaji-Ono (ASIACRYPT 1998) homogeneous projective mixed addition `madd-1998-cmo`. -/
def cmoMadd {F : Type*} [Field F] (P : F × F × F) (Q : F × F) : F × F × F :=
  let (X1, Y1, Z1) := P
  let (x2, y2) := Q
  let u := y2 * Z1 - Y1
  let v := x2 * Z1 - X1
  let A := u ^ 2 * Z1 - v ^ 3 - 2 * v ^ 2 * X1
  (v * A, u * (v ^ 2 * X1 - A) - v ^ 3 * Y1, v ^ 3 * Z1)

def affAdd {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Cohen-Miyaji-Ono (1998) Projective Short-Weierstrass Mixed Addition Homogeneity, Affine
    Equivalence & Homogeneous Curve Closure Theorem over ANY `Field F`. -/
theorem cmo1998_projective_mixed_add {F : Type*} [Field F]
    (a b X1 Y1 Z1 x2 y2 : F) :
    let (X3, Y3, Z3) := cmoMadd (X1, Y1, Z1) (x2, y2)
    (∀ l : F, cmoMadd (l * X1, l * Y1, l * Z1) (x2, y2) = (l ^ 4 * X3, l ^ 4 * Y3, l ^ 4 * Z3)) ∧
    (Z1 ≠ 0 → x2 * Z1 - X1 ≠ 0 → Z3 ≠ 0 ∧ (X3 / Z3, Y3 / Z3) = affAdd (X1 / Z1, Y1 / Z1) (x2, y2)) ∧
    (Y1 ^ 2 * Z1 = X1 ^ 3 + a * X1 * Z1 ^ 2 + b * Z1 ^ 3 →
      y2 ^ 2 = x2 ^ 3 + a * x2 + b →
      Y3 ^ 2 * Z3 = X3 ^ 3 + a * X3 * Z3 ^ 2 + b * Z3 ^ 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro l
    unfold cmoMadd; dsimp only
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  · intro hZ1 hv
    unfold cmoMadd affAdd; dsimp only
    have hZ3 : (x2 * Z1 - X1) ^ 3 * Z1 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hv) hZ1
    have hdx : x2 - X1 / Z1 ≠ 0 := by
      intro h0; apply hv
      have h1 : x2 = X1 / Z1 := sub_eq_zero.mp h0
      rw [h1, div_mul_cancel₀ _ hZ1, sub_self]
    set d := x2 * Z1 - X1
    have hd : d ≠ 0 := hv
    have hZ1x : (x2 - X1 / Z1) * Z1 = d := by dsimp only [d]; field_simp [hZ1]
    have hZ1y : (y2 - Y1 / Z1) * Z1 = y2 * Z1 - Y1 := by field_simp [hZ1]
    have hlam : (y2 - Y1 / Z1) / (x2 - X1 / Z1) = (y2 * Z1 - Y1) / d := by
      rw [div_eq_div_iff hdx hd]
      apply mul_right_cancel₀ hZ1
      calc (y2 - Y1 / Z1) * d * Z1 = ((y2 - Y1 / Z1) * Z1) * d := by ring
        _ = (y2 * Z1 - Y1) * d := by rw [hZ1y]
        _ = (y2 * Z1 - Y1) * ((x2 - X1 / Z1) * Z1) := by rw [hZ1x]
        _ = (y2 * Z1 - Y1) * (x2 - X1 / Z1) * Z1 := by ring
    refine ⟨hZ3, Prod.ext ?_ ?_⟩
    · rw [hlam]; field_simp [hZ1, hd]; dsimp only [d]; ring
    · rw [hlam]; field_simp [hZ1, hd]; dsimp only [d]; ring
  · intro hon1 hon2
    unfold cmoMadd; dsimp only
    set u := y2 * Z1 - Y1
    set v := x2 * Z1 - X1
    set A := u ^ 2 * Z1 - v ^ 3 - 2 * v ^ 2 * X1
    have hb : b = y2 ^ 2 - x2 ^ 3 - a * x2 := by rw [hon2]; ring
    have hav : a * v * Z1 ^ 2 = (y2 ^ 2 * Z1 ^ 3 - Y1 ^ 2 * Z1) - (x2 ^ 3 * Z1 ^ 3 - X1 ^ 3) := by
      have h1 : Y1 ^ 2 * Z1 = X1 ^ 3 + a * X1 * Z1 ^ 2 + (y2 ^ 2 - x2 ^ 3 - a * x2) * Z1 ^ 3 := by
        rw [← hb]; exact hon1
      calc a * v * Z1 ^ 2 = a * x2 * Z1 ^ 3 - a * X1 * Z1 ^ 2 := by dsimp only [v]; ring
        _ = (y2 ^ 2 * Z1 ^ 3 - (X1 ^ 3 + a * X1 * Z1 ^ 2 + (y2 ^ 2 - x2 ^ 3 - a * x2) * Z1 ^ 3)) -
              (x2 ^ 3 * Z1 ^ 3 - X1 ^ 3) := by ring
        _ = (y2 ^ 2 * Z1 ^ 3 - Y1 ^ 2 * Z1) - (x2 ^ 3 * Z1 ^ 3 - X1 ^ 3) := by rw [← h1]
    rw [← sub_eq_zero, hb]
    calc (u * (v ^ 2 * X1 - A) - v ^ 3 * Y1) ^ 2 * (v ^ 3 * Z1) -
         ((v * A) ^ 3 + a * (v * A) * (v ^ 3 * Z1) ^ 2 + (y2 ^ 2 - x2 ^ 3 - a * x2) * (v ^ 3 * Z1) ^ 3)
        = (u * (v ^ 2 * X1 - A) - v ^ 3 * Y1) ^ 2 * (v ^ 3 * Z1) -
          (v * A) ^ 3 - (y2 ^ 2 - x2 ^ 3) * (v ^ 3 * Z1) ^ 3 -
          (a * v * Z1 ^ 2) * (v ^ 6 * (A - v ^ 2 * x2 * Z1)) := by ring
      _ = (u * (v ^ 2 * X1 - A) - v ^ 3 * Y1) ^ 2 * (v ^ 3 * Z1) -
          (v * A) ^ 3 - (y2 ^ 2 - x2 ^ 3) * (v ^ 3 * Z1) ^ 3 -
          ((y2 ^ 2 * Z1 ^ 3 - Y1 ^ 2 * Z1) - (x2 ^ 3 * Z1 ^ 3 - X1 ^ 3)) *
            (v ^ 6 * (A - v ^ 2 * x2 * Z1)) := by rw [hav]
      _ = 0 := by dsimp only [A, u, v]; ring

end B35A_2
