import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# R174.2: Pollard's Kangaroo Interval-Centering Shift
In any `AddCommGroup G`, if `Q = k • P`, then `Q - a • P = (k - a) • P`.
-/

theorem kangaroo_interval_shift {G : Type*} [AddCommGroup G] (P Q : G) (a k : ℤ)
    (hQ : Q = k • P) :
    Q - a • P = (k - a) • P := by
  rw [hQ, sub_zsmul]
  abel
