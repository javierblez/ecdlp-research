import Mathlib.Tactic.Ring

namespace B13C_1

/-- Full short-Weierstrass projective Jacobian addition (`Z1`, `Z2` both arbitrary). -/
def jacAdd {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let U1 := X1 * Z2 ^ 2
  let U2 := X2 * Z1 ^ 2
  let S1 := Y1 * Z2 ^ 3
  let S2 := Y2 * Z1 ^ 3
  let H := U2 - U1
  let r := S2 - S1
  let HH := H ^ 2
  let HHH := H * HH
  let V := U1 * HH
  let X3 := r ^ 2 - HHH - 2 * V
  let Y3 := r * (V - X3) - S1 * HHH
  let Z3 := Z1 * Z2 * H
  (X3, Y3, Z3)

/-- Exact bi-projective Jacobian rescaling invariance: scaling `P1` by `(l1^2, l1^3, l1)` and
    `P2` by `(l2^2, l2^3, l2)` scales `jacAdd P1 P2` by `((l1*l2)^6, (l1*l2)^9, (l1*l2)^3)`. -/
theorem jacAdd_biprojective_scale {R : Type*} [CommRing R]
    (X1 Y1 Z1 X2 Y2 Z2 l1 l2 : R) :
    let res := jacAdd X1 Y1 Z1 X2 Y2 Z2
    jacAdd (l1 ^ 2 * X1) (l1 ^ 3 * Y1) (l1 * Z1) (l2 ^ 2 * X2) (l2 ^ 3 * Y2) (l2 * Z2) =
      ((l1 * l2) ^ 6 * res.1, (l1 * l2) ^ 9 * res.2.1, (l1 * l2) ^ 3 * res.2.2) := by
  unfold jacAdd
  dsimp only
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Exact negation equivariance of full Jacobian addition: `(-P1) + (-P2) = -(P1 + P2)`. -/
theorem jacAdd_neg_equiv {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) :
    let res := jacAdd X1 Y1 Z1 X2 Y2 Z2
    jacAdd X1 (-Y1) Z1 X2 (-Y2) Z2 = (res.1, -res.2.1, res.2.2) := by
  unfold jacAdd
  dsimp only
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end B13C_1
