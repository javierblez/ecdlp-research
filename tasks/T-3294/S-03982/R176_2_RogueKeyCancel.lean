import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R176.2: Naive Multisignature Rogue-Key Cancellation
In any `AddCommGroup G`, `Xv + (k • G0 - Xv) = k • G0`.
-/

theorem multisig_rogue_key_cancel {G : Type*} [AddCommGroup G] (G0 Xv : G) (k : ℤ) :
    Xv + (k • G0 - Xv) = k • G0 := by
  abel
