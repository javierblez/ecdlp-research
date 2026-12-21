import Mathlib.Tactic.Ring

namespace B04A_2

/-- Cleared-denominator sum of `x(P + Q)` and `x(P - Q)` on a Montgomery curve
    `B*y^2 = x^3 + A*x^2 + x`:
    `N_+ + N_- = 2 * ((x1 + x2)*(x1*x2 + 1) + 2*A*x1*x2)`. -/
theorem mont_xadd_xsub_sum {R : Type*} [CommRing R] (A B x1 y1 x2 y2 : R)
    (h1 : B * y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + x1)
    (h2 : B * y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + x2) :
    let Np := B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2
    let Nm := B * (y2 + y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2
    Np + Nm = 2 * ((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) := by
  dsimp only
  calc
    (B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) +
        (B * (y2 + y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2)
        = 2 * (B * y1 ^ 2) + 2 * (B * y2 ^ 2) - 2 * (A + x1 + x2) * (x2 - x1) ^ 2 := by ring
    _ = 2 * (x1 ^ 3 + A * x1 ^ 2 + x1) + 2 * (x2 ^ 3 + A * x2 ^ 2 + x2) -
        2 * (A + x1 + x2) * (x2 - x1) ^ 2 := by rw [h1, h2]
    _ = 2 * ((x1 + x2) * (x1 * x2 + 1) + 2 * A * x1 * x2) := by ring

/-- Exact Montgomery differential-addition product identity:
    `x(P + Q) * x(P - Q) = (x1*x2 - 1)^2 / (x1 - x2)^2` in cleared-denominator form
    `N_+ * N_- = (x2 - x1)^2 * (x1*x2 - 1)^2`. -/
theorem mont_xadd_xsub_product {R : Type*} [CommRing R] (A B x1 y1 x2 y2 : R)
    (h1 : B * y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + x1)
    (h2 : B * y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + x2) :
    let Np := B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2
    let Nm := B * (y2 + y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2
    Np * Nm = (x2 - x1) ^ 2 * (x1 * x2 - 1) ^ 2 := by
  dsimp only
  calc
    (B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) *
        (B * (y2 + y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2)
        = (B * y1 ^ 2 + B * y2 ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) ^ 2 -
          4 * (B * y1 ^ 2) * (B * y2 ^ 2) := by ring
    _ = ((x1 ^ 3 + A * x1 ^ 2 + x1) + (x2 ^ 3 + A * x2 ^ 2 + x2) -
          (A + x1 + x2) * (x2 - x1) ^ 2) ^ 2 -
        4 * (x1 ^ 3 + A * x1 ^ 2 + x1) * (x2 ^ 3 + A * x2 ^ 2 + x2) := by rw [h1, h2]
    _ = (x2 - x1) ^ 2 * (x1 * x2 - 1) ^ 2 := by ring

end B04A_2
