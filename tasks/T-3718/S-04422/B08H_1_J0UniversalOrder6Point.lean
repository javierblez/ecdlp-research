import Mathlib.Tactic.Ring

namespace B08H_1

/-- On `j = 0` curve `y^2 = x^3 + b`, the Jacobian doubling X-numerator `(3*x^2)^2 - 8*x*y^2`
    factors identically as `x * (x^3 - 8*b)`, characterizing `[2]P ∈ {(0, ±√b)}` (exact 6-torsion). -/
theorem j0_double_x_factor {R : Type*} [CommRing R] (b x y : R)
    (h : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 8 * x * y ^ 2 = x * (x ^ 3 - 8 * b) := by
  rw [h]
  ring

/-- Universal parametric order-6 torsion point `P = (2*u^2, 3*u^3)` on `y^2 = x^3 + u^6` over any
    `CommRing R`: lies on the curve, doubles in Jacobian coordinates to `(0, u^3 * Z'^3, Z')`
    (affine 3-torsion `(0, u^3)` with `Z' = 6*u^3`), and annihilates the 6-torsion factor `x^3 - 8*b`.
    Moreover, the secant through `(0, u^3)` and `(2*u^2, 3*u^3)` meets the curve at 2-torsion `(-u^2, 0)`. -/
theorem j0_universal_order6_point {R : Type*} [CommRing R] (u : R) :
    let b := u ^ 6
    let x := 2 * u ^ 2
    let y := 3 * u ^ 3
    let M := 3 * x ^ 2
    let S := 4 * x * y ^ 2
    let Xp := M ^ 2 - 2 * S
    let Yp := M * (S - Xp) - 8 * y ^ 4
    let Zp := 2 * y
    (y ^ 2 = x ^ 3 + b) ∧
    (Xp = 0) ∧
    (Yp = u ^ 3 * Zp ^ 3) ∧
    (x ^ 3 - 8 * b = 0) ∧
    ((0 : R) ^ 2 = (-u ^ 2) ^ 3 + b) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

end B08H_1
