import Mathlib.Tactic.Ring

namespace B03A_1

/-- Cleared-denominator curve preservation for the twisted Edwards complete addition law on
    `a*x^2 + y^2 = 1 + d*x^2*y^2` over any `CommRing R`. -/
theorem twisted_edwards_add_on_curve {R : Type*} [CommRing R]
    (a d x1 y1 x2 y2 : R)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    let X3 := x1 * y2 + y1 * x2
    let Y3 := y1 * y2 - a * x1 * x2
    let t := d * x1 * x2 * y1 * y2
    let Zx := 1 + t
    let Zy := 1 - t
    a * X3 ^ 2 * Zy ^ 2 + Y3 ^ 2 * Zx ^ 2 = Zx ^ 2 * Zy ^ 2 + d * X3 ^ 2 * Y3 ^ 2 := by
  dsimp only
  have hu1 : d * x1 ^ 2 * y1 ^ 2 = a * x1 ^ 2 + y1 ^ 2 - 1 := by
    have := congrArg (· - 1) h1
    simpa [add_sub_cancel_left] using this.symm
  have hu2 : d * x2 ^ 2 * y2 ^ 2 = a * x2 ^ 2 + y2 ^ 2 - 1 := by
    have := congrArg (· - 1) h2
    simpa [add_sub_cancel_left] using this.symm
  -- Absorb all powers of `d` into `u1 = d*x1^2*y1^2`, `u2 = d*x2^2*y2^2`, and `t = d*x1*x2*y1*y2`.
  have hrew :
      a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 -
      ((1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
       d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2) =
      (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) * (1 + (d * x1 ^ 2 * y1 ^ 2) * (d * x2 ^ 2 * y2 ^ 2)) -
      8 * a * (d * x1 ^ 2 * y1 ^ 2) * (x2 ^ 2 * y2 ^ 2) -
      (1 - (d * x1 ^ 2 * y1 ^ 2) * (d * x2 ^ 2 * y2 ^ 2)) ^ 2 -
      (d * x1 ^ 2 * y1 ^ 2) * (y2 ^ 2 - a * x2 ^ 2) ^ 2 -
      (d * x2 ^ 2 * y2 ^ 2) * (y1 ^ 2 - a * x1 ^ 2) ^ 2 := by
    ring
  -- Replace `d * x1^2 * y1^2` and `d * x2^2 * y2^2` in `hrew` — wait, `8*a*d*x1^2*y1^2*x2^2*y2^2` uses `u1` or `u2`!
  -- Actually `8*a*d*x1^2*y1^2*x2^2*y2^2` has only ONE `d`! Wait: let's check!
  have hrew2 :
      a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 -
      ((1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
       d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2) =
      (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) * (1 + (d * x1 ^ 2 * y1 ^ 2) * (d * x2 ^ 2 * y2 ^ 2)) -
      (1 - (d * x1 ^ 2 * y1 ^ 2) * (d * x2 ^ 2 * y2 ^ 2)) ^ 2 -
      (d * x1 ^ 2 * y1 ^ 2) * (y2 ^ 2 + a * x2 ^ 2) ^ 2 -
      (d * x2 ^ 2 * y2 ^ 2) * (y1 ^ 2 - a * x1 ^ 2) ^ 2 -
      4 * a * (d * x1 ^ 2 * y1 ^ 2) * x2 ^ 2 * y2 ^ 2 := by
    ring
  -- Check: `(y2^2 - a*x2^2)^2 + 4*a*x2^2*y2^2 = (y2^2 + a*x2^2)^2`!
  -- And `4*a*d*x1^2*y1^2*x2^2*y2^2 = 4*a*u1*x2^2*y2^2` ALSO equals `4*a*u2*x1^2*y1^2`!
  -- Wait: `(y1^2 - a*x1^2)^2 + 4*a*x1^2*y1^2 = (y1^2 + a*x1^2)^2`!
  have hsym :
      a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 -
      ((1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
       d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2) =
      (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) * (1 + (d * x1 ^ 2 * y1 ^ 2) * (d * x2 ^ 2 * y2 ^ 2)) -
      (1 - (d * x1 ^ 2 * y1 ^ 2) * (d * x2 ^ 2 * y2 ^ 2)) ^ 2 -
      (d * x1 ^ 2 * y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) ^ 2 -
      (d * x2 ^ 2 * y2 ^ 2) * (a * x1 ^ 2 + y1 ^ 2) ^ 2 := by
    ring
  rw [hu1, hu2] at hsym
  have hzero :
      (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) *
        (1 + (a * x1 ^ 2 + y1 ^ 2 - 1) * (a * x2 ^ 2 + y2 ^ 2 - 1)) -
      (1 - (a * x1 ^ 2 + y1 ^ 2 - 1) * (a * x2 ^ 2 + y2 ^ 2 - 1)) ^ 2 -
      (a * x1 ^ 2 + y1 ^ 2 - 1) * (a * x2 ^ 2 + y2 ^ 2) ^ 2 -
      (a * x2 ^ 2 + y2 ^ 2 - 1) * (a * x1 ^ 2 + y1 ^ 2) ^ 2 = 0 := by
    ring
  rw [hzero] at hsym
  exact sub_eq_zero.mp hsym

/-- Commutativity of the twisted Edwards addition numerators and denominators. -/
theorem twisted_edwards_add_comm {R : Type*} [CommRing R] (a d x1 y1 x2 y2 : R) :
    x1 * y2 + y1 * x2 = x2 * y1 + y2 * x1 ∧
    y1 * y2 - a * x1 * x2 = y2 * y1 - a * x2 * x1 ∧
    d * x1 * x2 * y1 * y2 = d * x2 * x1 * y2 * y1 := by
  refine ⟨by ring, by ring, by ring⟩

end B03A_1
