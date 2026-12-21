import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R163.1: Montgomery Ladder Differential Invariant (Both Bit Branches)
In any `AddCommGroup G`, both bit-0 `(2*R0, R0+R1)` and bit-1 `(R0+R1, 2*R1)`
branches preserve `R1' - R0' = R1 - R0`.
-/

theorem montgomery_ladder_diff_invariant {G : Type*} [AddCommGroup G] (R0 R1 : G) :
    ((R0 + R1) - (R0 + R0) = R1 - R0) ∧ ((R1 + R1) - (R0 + R1) = R1 - R0) := by
  constructor <;> abel
