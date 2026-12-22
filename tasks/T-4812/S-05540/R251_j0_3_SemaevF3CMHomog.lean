import Mathlib.Tactic

namespace ECDLP.R251J0

/-- CM `[omega]` weight-1 equivariance of Semaev's 3rd summation polynomial on j=0 curves:
    if `omega^3 = 1`, then `f_3(omega*x1, omega*x2, omega*x3) = omega * f_3(x1, x2, x3)`. -/
theorem semaev_f3_j0_cm_homog {R : Type*} [CommRing R]
    (x1 x2 x3 b omega : R)
    (hw3 : omega ^ 3 = 1) :
    let f3 := fun u v w : R =>
      (u - v) ^ 2 * w ^ 2 - 2 * (u * v * (u + v) + 2 * b) * w + (u ^ 2 * v ^ 2 - 4 * b * (u + v))
    f3 (omega * x1) (omega * x2) (omega * x3) = omega * f3 x1 x2 x3 := by
  dsimp only
  linear_combination
    omega * ((x1 - x2) ^ 2 * x3 ^ 2 - 2 * x1 * x2 * (x1 + x2) * x3 + x1 ^ 2 * x2 ^ 2) * hw3

end ECDLP.R251J0
