import Mathlib.Tactic

namespace ECDLP.R258J0

/-- Karatsuba 6-multiplication identity in the cubic tower `F_{p^6} = F_{p^2}[v] / (v^3 - xi)`:
    given `v^3 = xi`, `(a0 + a1*v + a2*v^2) * (b0 + b1*v + b2*v^2)` reduces from 9 to 6 base muls. -/
theorem fp6_karatsuba_mul {R : Type*} [CommRing R]
    (a0 a1 a2 b0 b1 b2 v xi : R)
    (hv3 : v ^ 3 = xi) :
    let v0 := a0 * b0
    let v1 := a1 * b1
    let v2 := a2 * b2
    (a0 + a1 * v + a2 * v ^ 2) * (b0 + b1 * v + b2 * v ^ 2) =
      (v0 + xi * ((a1 + a2) * (b1 + b2) - v1 - v2)) +
      ((a0 + a1) * (b0 + b1) - v0 - v1 + xi * v2) * v +
      ((a0 + a2) * (b0 + b2) - v0 - v2 + v1) * v ^ 2 := by
  dsimp only
  linear_combination (a1 * b2 + a2 * b1 + a2 * b2 * v) * hv3

end ECDLP.R258J0
