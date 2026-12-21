import Mathlib

namespace J0TorsionObstruction

variable {R : Type*} [CommRing R]

/-- Curve residual `y^2 - (x^3 + b)` for `y^2 = x^3 + b`. -/
def curve_eq (x y b : R) : R := y^2 - (x^3 + b)

/-- j=0 3-division polynomial `psi_3 = 3*x^4 + 12*b*x`. -/
def psi3_j0 (b x : R) : R := 3 * x^4 + 12 * b * x

/-- If `-b` is a cube `c^3`, the cubic splits completely using the cube root `w` of unity. -/
theorem j0_cube_root_split (w b c x : R)
    (hw : w^2 + w + 1 = 0) (hc : c^3 = -b) :
    x^3 + b = (x - c) * (x - w * c) * (x - w^2 * c) := by
  have hw3 : w^3 = 1 := by
    linear_combination (w - 1) * hw
  have hsum : 1 + w + w^2 = 0 := by
    linear_combination hw
  have hsum2 : w + w^2 + w^3 = 0 := by
    linear_combination hw + hw3
  calc
    x^3 + b = x^3 - c^3 := by rw [hc]; ring
    _ = x^3 - c * x^2 * (1 + w + w^2) +
          c^2 * x * (w + w^2 + w^3) - c^3 * w^3 := by
      rw [hsum, hsum2, hw3]; ring
    _ = (x - c) * (x - w * c) * (x - w^2 * c) := by ring

/-- The three points `(c,0)`, `(w*c,0)`, `(w^2*c,0)` lie on the j=0 curve. -/
theorem j0_cube_root_two_torsion (w b c : R)
    (hw : w^2 + w + 1 = 0) (hc : c^3 = -b) :
    curve_eq c 0 b = 0 ∧
      curve_eq (w * c) 0 b = 0 ∧
      curve_eq (w^2 * c) 0 b = 0 := by
  have hw3 : w^3 = 1 := by
    linear_combination (w - 1) * hw
  have hc0 : c^3 + b = 0 := by rw [hc]; ring
  have hwc : (w * c)^3 + b = 0 := by
    calc
      (w * c)^3 + b = w^3 * c^3 + b := by ring
      _ = 0 := by rw [hw3, hc]; ring
  have hw2c : (w^2 * c)^3 + b = 0 := by
    calc
      (w^2 * c)^3 + b = (w^3)^2 * c^3 + b := by ring
      _ = 0 := by rw [hw3, hc]; ring
  constructor
  · unfold curve_eq
    rw [hc0]
    ring
  constructor
  · unfold curve_eq
    rw [hwc]
    ring
  · unfold curve_eq
    rw [hw2c]
    ring

/-- If `b = y0^2`, then `(0, y0)` and `(0, -y0)` lie on the curve and `psi_3` vanishes at x=0. -/
theorem j0_rational_three_torsion (b y0 : R) (hb : b = y0^2) :
    curve_eq 0 y0 b = 0 ∧
      curve_eq 0 (-y0) b = 0 ∧
      psi3_j0 b 0 = 0 := by
  constructor
  · unfold curve_eq
    rw [hb]
    ring
  constructor
  · unfold curve_eq
    rw [hb]
    ring
  · unfold psi3_j0
    ring

lemma psi3_j0_origin (b y0 : R) : psi3_j0 b 0 = 0 := by
  unfold psi3_j0
  ring

end J0TorsionObstruction
