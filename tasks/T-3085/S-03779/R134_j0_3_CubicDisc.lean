import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R134_j0.3: Eisenstein Cubic Root Discriminant -27 * x^6
Over any commutative ring `R` with `w^2 + w + 1 = 0`, the discriminant of the
three cubic roots `(x, w*x, w^2*x)` equals `-27 * x^6`.
-/

theorem j0_cubic_roots_discriminant {R : Type*} [CommRing R] (x w : R)
    (hw : w ^ 2 + w + 1 = 0) :
    (x - w * x) ^ 2 * (w * x - w ^ 2 * x) ^ 2 * (w ^ 2 * x - x) ^ 2 = -27 * x ^ 6 := by
  have hcube : w ^ 3 = 1 := by
    calc w ^ 3 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
      _ = (w - 1) * 0 + 1 := by rw [hw]
      _ = 1 := by ring
  have h1 : (1 - w) * (1 - w ^ 2) = 3 := by
    calc (1 - w) * (1 - w ^ 2) = 1 - w - w ^ 2 + w ^ 3 := by ring
      _ = 1 - w - w ^ 2 + 1 := by rw [hcube]
      _ = 3 - (w ^ 2 + w + 1) := by ring
      _ = 3 - 0 := by rw [hw]
      _ = 3 := by ring
  have h2 : (1 - w) ^ 2 * (w - w ^ 2) ^ 2 * (w ^ 2 - 1) ^ 2 = -27 := by
    have ha : (w - w ^ 2) ^ 2 = w ^ 2 * (1 - w) ^ 2 := by ring
    have hb : (1 - w) ^ 2 = -3 * w := by
      calc (1 - w) ^ 2 = (w ^ 2 + w + 1) - 3 * w := by ring
        _ = 0 - 3 * w := by rw [hw]
        _ = -3 * w := by ring
    have hc : (w ^ 2 - 1) ^ 2 = (1 - w ^ 2) ^ 2 := by ring
    calc (1 - w) ^ 2 * (w - w ^ 2) ^ 2 * (w ^ 2 - 1) ^ 2
        = (1 - w) ^ 2 * (w ^ 2 * (1 - w) ^ 2) * (1 - w ^ 2) ^ 2 := by rw [ha, hc]
      _ = w ^ 2 * (1 - w) ^ 2 * ((1 - w) * (1 - w ^ 2)) ^ 2 := by ring
      _ = w ^ 2 * (-3 * w) * 3 ^ 2 := by rw [hb, h1]
      _ = -27 * w ^ 3 := by ring
      _ = -27 * 1 := by rw [hcube]
      _ = -27 := by ring
  calc (x - w * x) ^ 2 * (w * x - w ^ 2 * x) ^ 2 * (w ^ 2 * x - x) ^ 2
      = ((1 - w) ^ 2 * (w - w ^ 2) ^ 2 * (w ^ 2 - 1) ^ 2) * x ^ 6 := by ring
    _ = -27 * x ^ 6 := by rw [h2]
