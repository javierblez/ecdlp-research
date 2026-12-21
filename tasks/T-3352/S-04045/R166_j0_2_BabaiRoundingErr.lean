import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R166_j0.2: GLV Babai Rounding Exact Congruence Preservation
Proves over any `CommRing R` that if `(a1, b1)` and `(a2, b2)` lie in the GLV
kernel lattice (`a1 + b1 * lam = m1 * n`, `a2 + b2 * lam = m2 * n`), then the
Babai-rounded decomposition `(k1, k2) = (k - c1*a1 - c2*a2, -(c1*b1 + c2*b2))`
satisfies `k1 + k2 * lam = k - (c1 * m1 + c2 * m2) * n`.
-/

theorem glv_babai_rounding_congr {R : Type*} [CommRing R]
    (k c1 c2 a1 b1 a2 b2 lam m1 m2 n : R)
    (h1 : a1 + b1 * lam = m1 * n) (h2 : a2 + b2 * lam = m2 * n) :
    (k - c1 * a1 - c2 * a2) + (-(c1 * b1 + c2 * b2)) * lam =
      k - (c1 * m1 + c2 * m2) * n := by
  calc
    (k - c1 * a1 - c2 * a2) + (-(c1 * b1 + c2 * b2)) * lam
      = k - c1 * (a1 + b1 * lam) - c2 * (a2 + b2 * lam) := by ring
    _ = k - c1 * (m1 * n) - c2 * (m2 * n) := by rw [h1, h2]
    _ = k - (c1 * m1 + c2 * m2) * n := by ring
