import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B47A_1

def bjSlope {F : Type*} [Field F] (a x1 y1 x2 y2 : F) : F :=
  (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) / (y1 + y2)

def bjAdd {F : Type*} [Field F] (a x1 y1 x2 y2 : F) : F × F :=
  let s := bjSlope a x1 y1 x2 y2
  let x3 := s ^ 2 - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- Brier-Joye (PKC 2002) Unified Short-Weierstrass Addition & Doubling Theorem over ANY `Field F`:
    Chord Equivalence, Doubling Equivalence, Commutativity & Exact Curve Closure. -/
theorem brier_joye_unified_short_weierstrass_add {F : Type*} [Field F] (a b : F) :
    (∀ x1 y1 x2 y2 : F,
      y1 ^ 2 = x1 ^ 3 + a * x1 + b → y2 ^ 2 = x2 ^ 3 + a * x2 + b →
      x1 ≠ x2 → y1 + y2 ≠ 0 →
      bjSlope a x1 y1 x2 y2 = (y2 - y1) / (x2 - x1)) ∧
    (∀ x1 y1 : F, 2 * y1 ≠ 0 →
      bjSlope a x1 y1 x1 y1 = (3 * x1 ^ 2 + a) / (2 * y1)) ∧
    (∀ x1 y1 x2 y2 : F,
      y1 ^ 2 = x1 ^ 3 + a * x1 + b → y2 ^ 2 = x2 ^ 3 + a * x2 + b →
      y1 + y2 ≠ 0 →
      bjAdd a x1 y1 x2 y2 = bjAdd a x2 y2 x1 y1 ∧
      let (x3, y3) := bjAdd a x1 y1 x2 y2
      y3 ^ 2 = x3 ^ 3 + a * x3 + b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x1 y1 x2 y2 h1 h2 hne hys
    unfold bjSlope
    have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [div_eq_div_iff hys hdx]
    calc (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) * (x2 - x1)
        = (x2 ^ 3 + a * x2 + b) - (x1 ^ 3 + a * x1 + b) := by ring
      _ = y2 ^ 2 - y1 ^ 2 := by rw [← h1, ← h2]
      _ = (y2 - y1) * (y1 + y2) := by ring
  · intro x1 y1 h2y
    unfold bjSlope
    have hsum : y1 + y1 = 2 * y1 := by ring
    rw [hsum]; congr 1; ring
  · intro x1 y1 x2 y2 h1 h2 hys
    have hdiff : (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) = (y2 - y1) * (y1 + y2) := by
      calc (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a)
          = (x2 ^ 3 + a * x2 + b) - (x1 ^ 3 + a * x1 + b) := by ring
        _ = y2 ^ 2 - y1 ^ 2 := by rw [← h1, ← h2]
        _ = (y2 - y1) * (y1 + y2) := by ring
    have hs_eq : bjSlope a x1 y1 x2 y2 = bjSlope a x2 y2 x1 y1 := by
      unfold bjSlope
      have h1' : x1 ^ 2 + x1 * x2 + x2 ^ 2 + a = x2 ^ 2 + x2 * x1 + x1 ^ 2 + a := by ring
      have h2' : y1 + y2 = y2 + y1 := add_comm y1 y2
      rw [h1', h2']
    have hs_diff : bjSlope a x1 y1 x2 y2 * (x2 - x1) = y2 - y1 := by
      unfold bjSlope; rw [div_mul_eq_mul_div, div_eq_iff hys]
      calc (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) * (x2 - x1) = (x2 - x1) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) := by ring
        _ = (y2 - y1) * (y1 + y2) := hdiff
    constructor
    · unfold bjAdd; dsimp only
      apply Prod.ext
      · rw [hs_eq]; ring
      · rw [← hs_eq]
        have hx : (bjSlope a x1 y1 x2 y2) ^ 2 - x1 - x2 = (bjSlope a x1 y1 x2 y2) ^ 2 - x2 - x1 := by ring
        rw [← hx]
        calc bjSlope a x1 y1 x2 y2 * (x1 - ((bjSlope a x1 y1 x2 y2) ^ 2 - x1 - x2)) - y1
            = bjSlope a x1 y1 x2 y2 * (x2 - ((bjSlope a x1 y1 x2 y2) ^ 2 - x1 - x2)) -
              (bjSlope a x1 y1 x2 y2 * (x2 - x1)) - y1 := by ring
          _ = bjSlope a x1 y1 x2 y2 * (x2 - ((bjSlope a x1 y1 x2 y2) ^ 2 - x1 - x2)) - (y2 - y1) - y1 := by
              rw [hs_diff]
          _ = bjSlope a x1 y1 x2 y2 * (x2 - ((bjSlope a x1 y1 x2 y2) ^ 2 - x1 - x2)) - y2 := by ring
    · unfold bjAdd; dsimp only
      set s := bjSlope a x1 y1 x2 y2
      have hsc : s * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 + a := by
        dsimp only [s]; unfold bjSlope; exact div_mul_cancel₀ _ hys
      have hsy : s * (x1 - (s ^ 2 - x1 - x2)) - y1 =
          s * (x1 - (s ^ 2 - x1 - x2)) - y1 := rfl
      have hkey : s * (x2 - x1) = y2 - y1 := hs_diff
      have h2y1 : y1 + y2 = 2 * y1 + s * (x2 - x1) := by
        rw [hkey]; ring
      have h2sy1 : 2 * s * y1 = x1 ^ 2 + x1 * x2 + x2 ^ 2 + a - s ^ 2 * (x2 - x1) := by
        calc 2 * s * y1 = s * (2 * y1 + s * (x2 - x1)) - s ^ 2 * (x2 - x1) := by ring
          _ = s * (y1 + y2) - s ^ 2 * (x2 - x1) := by rw [← h2y1]
          _ = x1 ^ 2 + x1 * x2 + x2 ^ 2 + a - s ^ 2 * (x2 - x1) := by rw [hsc]
      calc (s * (x1 - (s ^ 2 - x1 - x2)) - y1) ^ 2
          = s ^ 2 * (2 * x1 + x2 - s ^ 2) ^ 2 - (2 * s * y1) * (2 * x1 + x2 - s ^ 2) + y1 ^ 2 := by ring
        _ = s ^ 2 * (2 * x1 + x2 - s ^ 2) ^ 2 -
            (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a - s ^ 2 * (x2 - x1)) * (2 * x1 + x2 - s ^ 2) +
            (x1 ^ 3 + a * x1 + b) := by rw [h2sy1, h1]
        _ = (s ^ 2 - x1 - x2) ^ 3 + a * (s ^ 2 - x1 - x2) + b := by ring

end B47A_1
