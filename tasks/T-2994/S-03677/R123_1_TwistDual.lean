import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R123.1: Quadratic-Twist Order Duality
For any elliptic curve `E/F_p` with `#E(F_p) = p + 1 - t` and quadratic twist `#E'(F_p) = p + 1 + t`,
`N + N_tw = 2*p + 2` and `N * N_tw = (p + 1)^2 - t^2`.
-/

theorem twist_order_duality
    {R : Type*} [CommRing R] (p t N N_tw : R)
    (hN : N = p + 1 - t) (hNtw : N_tw = p + 1 + t) :
    N + N_tw = 2 * p + 2 ∧ N * N_tw = (p + 1) ^ 2 - t ^ 2 := by
  rw [hN, hNtw]
  constructor <;> ring
