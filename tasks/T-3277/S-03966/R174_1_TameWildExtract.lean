import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R174.1: Pollard's Kangaroo Tame/Wild Collision Key Extraction
In any `AddCommGroup G`, if `T = (b + dT) • P`, `W = Q + dW • P`, and `T = W`,
then `(b + dT - dW) • P = Q`.
-/

theorem kangaroo_tame_wild_extract {G : Type*} [AddCommGroup G] (P Q T W : G) (b dT dW : ℤ)
    (hT : T = (b + dT) • P) (hW : W = Q + dW • P) (hcol : T = W) :
    (b + dT - dW) • P = Q := by
  have heq : (b + dT) • P = Q + dW • P := by rw [← hT, ← hW, hcol]
  rw [sub_zsmul, heq]
  abel
