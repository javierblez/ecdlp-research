import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B39H_2

def lineDbl {F : Type*} [Field F] (xT yT xP yP : F) : F :=
  2 * yT * (yP - yT) - 3 * xT ^ 2 * (xP - xT)

def lineAdd {F : Type*} [Field F] (xT yT xQ yQ xP yP : F) : F :=
  (xQ - xT) * (yP - yT) - (yQ - yT) * (xP - xT)

def j0Dbl {F : Type*} [Field F] (x y : F) : F × F :=
  let s := (3 * x ^ 2) / (2 * y)
  let x3 := s ^ 2 - 2 * x
  (x3, s * (x - x3) - y)

def j0Add {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F × F :=
  let s := (y2 - y1) / (x2 - x1)
  let x3 := s ^ 2 - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- `j = 0` Miller-Loop Tangent & Chord Line Exact Divisor Vanishing at `-[2]T` and `-(T + Q)`,
    Sextic-Twist Homogeneity (`u^6`, `u^5`) & CM `ω`-Invariance Theorem over ANY `Field F`. -/
theorem j0_miller_line_vanishing_and_twist_homog {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) :
    (∀ xT yT : F, yT ≠ 0 →
      let (x2, y2) := j0Dbl xT yT
      lineDbl xT yT xT yT = 0 ∧ lineDbl xT yT x2 (-y2) = 0) ∧
    (∀ xT yT xQ yQ : F, xT ≠ xQ →
      let (x3, y3) := j0Add xT yT xQ yQ
      lineAdd xT yT xQ yQ xT yT = 0 ∧
      lineAdd xT yT xQ yQ xQ yQ = 0 ∧
      lineAdd xT yT xQ yQ x3 (-y3) = 0) ∧
    (∀ u xT yT xQ yQ xP yP : F,
      lineDbl (u ^ 2 * xT) (u ^ 3 * yT) (u ^ 2 * xP) (u ^ 3 * yP) = u ^ 6 * lineDbl xT yT xP yP ∧
      lineAdd (u ^ 2 * xT) (u ^ 3 * yT) (u ^ 2 * xQ) (u ^ 3 * yQ) (u ^ 2 * xP) (u ^ 3 * yP) =
        u ^ 5 * lineAdd xT yT xQ yQ xP yP) ∧
    (∀ ω xT yT xP yP : F, ω ^ 3 = 1 →
      lineDbl (ω * xT) yT (ω * xP) yP = lineDbl xT yT xP yP) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro xT yT hyT
    unfold j0Dbl lineDbl; dsimp only
    constructor
    · ring
    · field_simp [h2, hyT]; ring
  · intro xT yT xQ yQ hne
    have hdx : xQ - xT ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    unfold j0Add lineAdd; dsimp only
    refine ⟨by ring, by ring, ?_⟩
    field_simp [hdx]; ring
  · intro u xT yT xQ yQ xP yP
    unfold lineDbl lineAdd
    exact ⟨by ring, by ring⟩
  · intro ω xT yT xP yP hω3
    unfold lineDbl
    calc 2 * yT * (yP - yT) - 3 * (ω * xT) ^ 2 * (ω * xP - ω * xT)
        = 2 * yT * (yP - yT) - 3 * ω ^ 3 * xT ^ 2 * (xP - xT) := by ring
      _ = 2 * yT * (yP - yT) - 3 * 1 * xT ^ 2 * (xP - xT) := by rw [hω3]
      _ = 2 * yT * (yP - yT) - 3 * xT ^ 2 * (xP - xT) := by ring

end B39H_2
