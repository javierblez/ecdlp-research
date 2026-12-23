import Mathlib

open scoped Classical
open WeierstrassCurve

namespace CurveSubgroupOddSum

/-- Generic short Weierstrass curve `y² = x³ + a x + b`. -/
def shortCurveGen (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- The affine `y`-coordinate of a nonsingular point, set to `0` at infinity. -/
def pointY {F : Type*} [Field F] (a b : F) :
    Affine.Point (shortCurveGen F a b) → F
  | 0 => 0
  | Affine.Point.some _ y _ => y

lemma pointY_zero {F : Type*} [Field F] (a b : F) :
    pointY a b (0 : Affine.Point (shortCurveGen F a b)) = 0 := rfl

lemma pointY_neg {F : Type*} [Field F] (a b : F)
    (P : Affine.Point (shortCurveGen F a b)) :
    pointY a b (-P) = -pointY a b P := by
  cases P with
  | zero =>
      change pointY a b (Affine.Point.zero) = -pointY a b Affine.Point.zero
      simp [pointY]
  | some x y h =>
      rw [Affine.Point.neg_some]
      simp [pointY, Affine.negY, shortCurveGen]

lemma pointY_eq_zero_of_neg_eq {F : Type*} [Field F] (a b : F) (h2 : (2 : F) ≠ 0)
    {P : Affine.Point (shortCurveGen F a b)} (h : P = -P) :
    pointY a b P = 0 := by
  cases P with
  | zero => rfl
  | some x y hns =>
      have hyeq : y = -y := by
        have h' := congrArg (pointY a b) h
        rw [pointY_neg a b] at h'
        simpa [pointY] using h'
      have h2y : (2 : F) * y = 0 := by linear_combination hyeq
      have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2
      simp [pointY, hy0]

/-- For a finite additive subgroup `H` of the nonsingular points of a short
Weierstrass curve in characteristic not 2, the sum of the affine `y`-coordinates
over `H` vanishes. -/
theorem finite_subgroup_sum_pointY_eq_zero {F : Type*} [Field F] [DecidableEq F]
    (a b : F) (h2 : (2 : F) ≠ 0)
    (H : AddSubgroup (Affine.Point (shortCurveGen F a b))) [Fintype H] :
    ∑ P : H, pointY a b (P : Affine.Point (shortCurveGen F a b)) = 0 := by
  classical
  let f : H → F := fun P => pointY a b (P : Affine.Point (shortCurveGen F a b))
  have hf : ∀ P : H, f (-P) = -f P := by
    intro P
    change pointY a b (-(P : Affine.Point (shortCurveGen F a b))) =
      -pointY a b (P : Affine.Point (shortCurveGen F a b))
    exact pointY_neg a b (P : Affine.Point (shortCurveGen F a b))
  have hfix : ∀ P : H, P = -P → f P = 0 := by
    intro P hP
    apply pointY_eq_zero_of_neg_eq a b h2
    exact congrArg Subtype.val hP
  refine Finset.sum_ninvolution (s := Finset.univ) (f := f) (g := fun P => -P) ?_ ?_ ?_ ?_
  · intro P
    rw [hf P]
    exact add_neg_cancel (f P)
  · intro P hP hg
    exact hP (hfix P hg.symm)
  · intro P
    exact Finset.mem_univ _
  · intro P
    exact neg_neg P

end CurveSubgroupOddSum
