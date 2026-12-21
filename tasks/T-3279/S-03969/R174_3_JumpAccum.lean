import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R174.3: Pollard's Kangaroo Jump-Distance Accumulation Invariant
In any `AddCommGroup G`, if `R = Q + d • P`, then `R + s • P = Q + (d + s) • P`.
-/

theorem kangaroo_jump_accum {G : Type*} [AddCommGroup G] (P Q R : G) (d s : ℤ)
    (hR : R = Q + d • P) :
    R + s • P = Q + (d + s) • P := by
  rw [hR, add_zsmul]
  abel
