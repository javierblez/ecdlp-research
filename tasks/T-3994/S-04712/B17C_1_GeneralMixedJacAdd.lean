import Mathlib.Tactic.Ring

namespace B17C_1

def jacRes {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)

def affRes {R : Type*} [CommRing R] (a b x y : R) : R :=
  y ^ 2 - (x ^ 3 + a * x + b)

/-- General `(a, b)` Mixed Jacobian-Affine Addition (`madd`, `Z2 = 1`). -/
def madd {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let U2 := x2 * Z1 ^ 2
  let S2 := y2 * Z1 ^ 3
  let H := U2 - X1
  let r := S2 - Y1
  let HH := H ^ 2
  let HHH := H * HH
  let V := X1 * HH
  let X3 := r ^ 2 - HHH - 2 * V
  let Y3 := r * (V - X3) - Y1 * HHH
  (X3, Y3, Z1 * H)

/-- Exact polynomial ideal closure identity and negation equivariance for general `(a, b)` Mixed
    Jacobian-Affine Addition (`madd`, `Z2 = 1`) over ANY `CommRing R`. -/
theorem general_madd_closure_and_neg {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 x2 y2 : R)
    (h1 : jacRes a b X1 Y1 Z1 = 0) (h2 : affRes a b x2 y2 = 0) :
    let P3 := madd X1 Y1 Z1 x2 y2
    (jacRes a b P3.1 P3.2.1 P3.2.2 = 0) ∧
    (madd X1 (-Y1) Z1 x2 (-y2) = (P3.1, -P3.2.1, P3.2.2)) := by
  dsimp only
  let H := x2 * Z1 ^ 2 - X1
  let V := X1 * H ^ 2
  let X3 := (y2 * Z1 ^ 3 - Y1) ^ 2 - H * H ^ 2 - 2 * V
  have hid :
      jacRes a b (madd X1 Y1 Z1 x2 y2).1 (madd X1 Y1 Z1 x2 y2).2.1 (madd X1 Y1 Z1 x2 y2).2.2 =
      H ^ 6 * jacRes a b X1 Y1 Z1 +
      (V - X3) * H ^ 3 * (jacRes a b X1 Y1 Z1 - Z1 ^ 6 * affRes a b x2 y2) := by
    unfold jacRes affRes madd
    dsimp only [H, V, X3]
    ring
  constructor
  · rw [hid, h1, h2]; ring
  · unfold madd
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B17C_1
