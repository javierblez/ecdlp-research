import Mathlib.Tactic.Ring

namespace B09C_2

/-- General short-Weierstrass Jacobian mixed addition (`Z2 = 1`) for arbitrary `(a, b)`. -/
def swMixedAdd {R : Type*} [CommRing R] (X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let Z1Z1 := Z1 ^ 2
  let U2 := x2 * Z1Z1
  let S2 := y2 * Z1 * Z1Z1
  let H := U2 - X1
  let r := S2 - Y1
  let HH := H ^ 2
  let HHH := H * HH
  let V := X1 * HH
  let X3 := r ^ 2 - HHH - 2 * V
  let Y3 := r * (V - X3) - Y1 * HHH
  let Z3 := Z1 * H
  (X3, Y3, Z3)

/-- Exact general `(a, b)` Jacobian mixed-addition curve closure over any `CommRing R`:
    no restriction on `a`, `b`, or characteristic. -/
theorem swMixedAdd_curve_closure {R : Type*} [CommRing R] (a b X1 Y1 Z1 x2 y2 : R)
    (h1 : Y1 ^ 2 = X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let res := swMixedAdd X1 Y1 Z1 x2 y2
    res.2.1 ^ 2 = res.1 ^ 3 + a * res.1 * res.2.2 ^ 4 + b * res.2.2 ^ 6 := by
  unfold swMixedAdd
  dsimp only
  set H : R := x2 * Z1 ^ 2 - X1
  set r : R := y2 * Z1 * Z1 ^ 2 - Y1
  set V : R := X1 * H ^ 2
  set X3 : R := r ^ 2 - H * H ^ 2 - 2 * V
  set Y3 : R := r * (V - X3) - Y1 * (H * H ^ 2)
  set Z3 : R := Z1 * H
  have h2rY1 : 2 * r * Y1 = H * (3 * X1 ^ 2 + 3 * X1 * H + H ^ 2 + a * Z1 ^ 4) - r ^ 2 := by
    have hdiff : (y2 * Z1 * Z1 ^ 2) ^ 2 - Y1 ^ 2 =
        H * (3 * X1 ^ 2 + 3 * X1 * H + H ^ 2 + a * Z1 ^ 4) := by
      calc (y2 * Z1 * Z1 ^ 2) ^ 2 - Y1 ^ 2
          = y2 ^ 2 * Z1 ^ 6 - Y1 ^ 2 := by ring
        _ = (x2 ^ 3 + a * x2 + b) * Z1 ^ 6 - (X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6) := by rw [h2, h1]
        _ = H * (3 * X1 ^ 2 + 3 * X1 * H + H ^ 2 + a * Z1 ^ 4) := by
            dsimp only [H]; ring
    calc 2 * r * Y1 = ((y2 * Z1 * Z1 ^ 2) ^ 2 - Y1 ^ 2) - r ^ 2 := by
          dsimp only [r]; ring
      _ = H * (3 * X1 ^ 2 + 3 * X1 * H + H ^ 2 + a * Z1 ^ 4) - r ^ 2 := by rw [hdiff]
  calc Y3 ^ 2
      = r ^ 2 * (V - X3) ^ 2 - (2 * r * Y1) * H ^ 3 * (V - X3) + H ^ 6 * Y1 ^ 2 := by
          dsimp only [Y3]; ring
    _ = r ^ 2 * (V - X3) ^ 2 -
          (H * (3 * X1 ^ 2 + 3 * X1 * H + H ^ 2 + a * Z1 ^ 4) - r ^ 2) * H ^ 3 * (V - X3) +
          H ^ 6 * (X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6) := by rw [h2rY1, h1]
    _ = X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6 := by
          dsimp only [X3, V, Z3]; ring

/-- Chudnovsky Jacobian coordinate invariant `(Z2 = Z^2, Z3 = Z^3)` preservation under rescaling. -/
theorem chudnovsky_scale_invariant {R : Type*} [CommRing R] (X Y Z Z2 Z3 lam : R)
    (h2 : Z2 = Z ^ 2) (h3 : Z3 = Z ^ 3) :
    lam ^ 2 * Z2 = (lam * Z) ^ 2 ∧ lam ^ 3 * Z3 = (lam * Z) ^ 3 := by
  rw [h2, h3]
  exact ⟨by ring, by ring⟩

end B09C_2
