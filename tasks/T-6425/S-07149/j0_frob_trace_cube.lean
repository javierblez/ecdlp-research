import Mathlib.Tactic

/-!
Weil trace recurrence for the cubic extension.
If t = alpha + beta and p = alpha * beta, then
alpha^3 + beta^3 = t^3 - 3 p t.
-/

/-- The cubic Frobenius trace satisfies `t3 = t^3 - 3 p t`. -/
theorem j0_frob_trace_cube {R : Type*} [CommRing R]
    (alpha beta t p t3 : R)
    (ht : t = alpha + beta)
    (hp : p = alpha * beta)
    (ht3 : t3 = alpha ^ 3 + beta ^ 3) :
    t3 = t ^ 3 - 3 * p * t := by
  rw [ht3, ht, hp]
  ring
