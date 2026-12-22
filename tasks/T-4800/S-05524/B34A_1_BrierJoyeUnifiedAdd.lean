import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B34A_1

/-- Brier-Joye (PKC 2002) unified addition formula for `y^2 = x^3 + a*x + b` (`y1 + y2 ≠ 0`). -/
def bjAdd {F : Type*} [Field F] (a : F) (P Q : F × F) : F × F :=
  let (x1, y1) := P
  let (x2, y2) := Q
  let lam := (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) / (y1 + y2)
  let x3 := lam ^ 2 - x1 - x2
  (x3, lam * (x1 - x3) - y1)

def affAdd {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

def affDbl {F : Type*} [Field F] (a : F) (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2 + a) / (2 * P.2)
  let x3 := lam ^ 2 - 2 * P.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Brier-Joye (PKC 2002) Unified Short-Weierstrass Addition Unification, Commutativity & Curve
    Closure Theorem over ANY `Field F` (`2 ≠ 0`). -/
theorem brier_joye_unified_addition {F : Type*} [Field F]
    (a b x1 y1 x2 y2 : F) (h2 : (2 : F) ≠ 0)
    (hon1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hon2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    (x1 ≠ x2 → y1 + y2 ≠ 0 → bjAdd a (x1, y1) (x2, y2) = affAdd (x1, y1) (x2, y2)) ∧
    (y1 ≠ 0 → bjAdd a (x1, y1) (x1, y1) = affDbl a (x1, y1)) ∧
    (y1 + y2 ≠ 0 → bjAdd a (x1, y1) (x2, y2) = bjAdd a (x2, y2) (x1, y1)) ∧
    (y1 + y2 ≠ 0 →
      let (x3, y3) := bjAdd a (x1, y1) (x2, y2)
      y3 ^ 2 = x3 ^ 3 + a * x3 + b) := by
  have hdiff : (y2 - y1) * (y1 + y2) = (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) := by
    calc (y2 - y1) * (y1 + y2) = y2 ^ 2 - y1 ^ 2 := by ring
      _ = (x2 ^ 3 + a * x2 + b) - (x1 ^ 3 + a * x1 + b) := by rw [hon1, hon2]
      _ = (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne hysum
    have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hlam : (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) / (y1 + y2) = (y2 - y1) / (x2 - x1) := by
      rw [div_eq_div_iff hysum hdx]
      calc (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) * (x2 - x1)
          = (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) := by ring
        _ = (y2 - y1) * (y1 + y2) := hdiff.symm
    unfold bjAdd affAdd; dsimp only; rw [hlam]
  · intro hy1
    have hlam : (x1 ^ 2 + x1 * x1 + x1 ^ 2 + a) / (y1 + y1) = (3 * x1 ^ 2 + a) / (2 * y1) := by
      congr 1 <;> ring
    unfold bjAdd affDbl; dsimp only; rw [hlam]
    apply Prod.ext <;> ring
  · intro hysum
    unfold bjAdd; dsimp only
    have hlam_sym : (x2 ^ 2 + x2 * x1 + x1 ^ 2 + a) / (y2 + y1) =
        (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) / (y1 + y2) := by
      congr 1 <;> ring
    rw [hlam_sym]
    set s := (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) / (y1 + y2)
    apply Prod.ext
    · ring
    · have hs : s * (x1 - x2) = y1 - y2 := by
        have hys : y1 + y2 ≠ 0 := hysum
        have hmul : s * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 + a := by
          dsimp only [s]; exact div_mul_cancel₀ _ hys
        apply mul_right_cancel₀ hys
        calc s * (x1 - x2) * (y1 + y2) = s * (y1 + y2) * (x1 - x2) := by ring
          _ = (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) * (x1 - x2) := by rw [hmul]
          _ = -((x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a)) := by ring
          _ = -((y2 - y1) * (y1 + y2)) := by rw [← hdiff]
          _ = (y1 - y2) * (y1 + y2) := by ring
      calc s * (x1 - (s ^ 2 - x1 - x2)) - y1
          = s * (x2 - (s ^ 2 - x2 - x1)) - y2 + (s * (x1 - x2) - (y1 - y2)) := by ring
        _ = s * (x2 - (s ^ 2 - x2 - x1)) - y2 + ((y1 - y2) - (y1 - y2)) := by rw [hs]
        _ = s * (x2 - (s ^ 2 - x2 - x1)) - y2 := by ring
  · intro hysum
    unfold bjAdd; dsimp only
    set s := (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) / (y1 + y2)
    set x3 := s ^ 2 - x1 - x2
    have hys : y1 + y2 ≠ 0 := hysum
    have hmul : s * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 + a := by
      dsimp only [s]; exact div_mul_cancel₀ _ hys
    have hsdx : s * (x2 - x1) = y2 - y1 := by
      apply mul_right_cancel₀ hys
      calc s * (x2 - x1) * (y1 + y2) = s * (y1 + y2) * (x2 - x1) := by ring
        _ = (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) * (x2 - x1) := by rw [hmul]
        _ = (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) := by ring
        _ = (y2 - y1) * (y1 + y2) := hdiff.symm
    rw [← sub_eq_zero]
    calc (s * (x1 - x3) - y1) ^ 2 - (x3 ^ 3 + a * x3 + b)
        = (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) +
          (x1 - x3) * (s * (y2 - y1 - s * (x2 - x1)) +
            ((x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) - s * (y1 + y2))) := by
              dsimp only [x3]; ring
      _ = (y1 ^ 2 - y1 ^ 2) +
          (x1 - x3) * (s * (y2 - y1 - (y2 - y1)) +
            ((x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) - (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a))) := by
              rw [← hon1, hsdx, hmul]
      _ = 0 := by ring

end B34A_1
