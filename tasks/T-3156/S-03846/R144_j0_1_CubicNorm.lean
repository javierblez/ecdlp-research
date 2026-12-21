import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R144_j0.1: F_{p^6} Cubic-Extension Norm Adjugate Identity
Over any commutative ring `R` with `v^3 = xi`, multiplying `a + b*v + c*v^2` by
its cubic adjugate yields the `F_{p^2}` norm `a^3 + xi*b^3 + xi^2*c^3 - 3*xi*a*b*c`.
-/

theorem fp6_cubic_norm_factor {R : Type*} [CommRing R] (a b c xi v : R)
    (hv : v ^ 3 = xi) :
    (a + b * v + c * v ^ 2) *
      ((a ^ 2 - xi * b * c) + (xi * c ^ 2 - a * b) * v + (b ^ 2 - a * c) * v ^ 2) =
    a ^ 3 + xi * b ^ 3 + xi ^ 2 * c ^ 3 - 3 * xi * a * b * c := by
  calc (a + b * v + c * v ^ 2) *
        ((a ^ 2 - xi * b * c) + (xi * c ^ 2 - a * b) * v + (b ^ 2 - a * c) * v ^ 2)
      = (a ^ 3 + xi * b ^ 3 + xi ^ 2 * c ^ 3 - 3 * xi * a * b * c) +
        (b ^ 3 + xi * c ^ 3 - 2 * a * b * c + (b ^ 2 * c - a * c ^ 2) * v) * (v ^ 3 - xi) := by ring
    _ = (a ^ 3 + xi * b ^ 3 + xi ^ 2 * c ^ 3 - 3 * xi * a * b * c) +
        (b ^ 3 + xi * c ^ 3 - 2 * a * b * c + (b ^ 2 * c - a * c ^ 2) * v) * (xi - xi) := by rw [hv]
    _ = a ^ 3 + xi * b ^ 3 + xi ^ 2 * c ^ 3 - 3 * xi * a * b * c := by ring
