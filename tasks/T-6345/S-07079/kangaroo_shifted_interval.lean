import Mathlib.Tactic

/-!
Interval centering for Pollard's kangaroo method.
If the shifted target satisfies `kp • G0 = Q - m • G0`, then the original
discrete logarithm is recovered by `(kp + m) • G0 = Q`.
-/

/-- Recover the unshifted discrete logarithm from a centered solve. -/
theorem kangaroo_shifted_interval {G : Type*} [AddCommGroup G]
    (G0 Q : G) (kp m : ℤ) (h : kp • G0 = Q - m • G0) :
    (kp + m) • G0 = Q := by
  rw [add_smul, h]
  abel
