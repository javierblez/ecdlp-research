import Mathlib.Tactic.Ring

namespace B13C_2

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

/-- Exact curve closure of full general `(a, b)` projective Jacobian addition over ANY `CommRing R`
    with arbitrary `Z1, Z2` (zero divisions, arbitrary characteristic). -/
theorem jacAdd_curve_closure {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : Y1 ^ 2 = X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6)
    (h2 : Y2 ^ 2 = X2 ^ 3 + a * X2 * Z2 ^ 4 + b * Z2 ^ 6) :
    let res := jacAdd X1 Y1 Z1 X2 Y2 Z2
    res.2.1 ^ 2 = res.1 ^ 3 + a * res.1 * res.2.2 ^ 4 + b * res.2.2 ^ 6 := by
  unfold jacAdd
  dsimp only
  set U1 : R := X1 * Z2 ^ 2
  set U2 : R := X2 * Z1 ^ 2
  set S1 : R := Y1 * Z2 ^ 3
  set S2 : R := Y2 * Z1 ^ 3
  set H : R := U2 - U1
  set r : R := S2 - S1
  set V : R := U1 * H ^ 2
  set X3 : R := r ^ 2 - H * H ^ 2 - 2 * V
  set Y3 : R := r * (V - X3) - S1 * (H * H ^ 2)
  set Z3 : R := Z1 * Z2 * H
  have hS1 : S1 ^ 2 = U1 ^ 3 + a * U1 * (Z1 * Z2) ^ 4 + b * (Z1 * Z2) ^ 6 := by
    dsimp only [S1, U1]
    calc (Y1 * Z2 ^ 3) ^ 2 = Y1 ^ 2 * Z2 ^ 6 := by ring
      _ = (X1 ^ 3 + a * X1 * Z1 ^ 4 + b * Z1 ^ 6) * Z2 ^ 6 := by rw [h1]
      _ = (X1 * Z2 ^ 2) ^ 3 + a * (X1 * Z2 ^ 2) * (Z1 * Z2) ^ 4 + b * (Z1 * Z2) ^ 6 := by ring
  have hS2 : S2 ^ 2 = U2 ^ 3 + a * U2 * (Z1 * Z2) ^ 4 + b * (Z1 * Z2) ^ 6 := by
    dsimp only [S2, U2]
    calc (Y2 * Z1 ^ 3) ^ 2 = Y2 ^ 2 * Z1 ^ 6 := by ring
      _ = (X2 ^ 3 + a * X2 * Z2 ^ 4 + b * Z2 ^ 6) * Z1 ^ 6 := by rw [h2]
      _ = (X2 * Z1 ^ 2) ^ 3 + a * (X2 * Z1 ^ 2) * (Z1 * Z2) ^ 4 + b * (Z1 * Z2) ^ 6 := by ring
  have h2rS1 : 2 * r * S1 = H * (3 * U1 ^ 2 + 3 * U1 * H + H ^ 2 + a * (Z1 * Z2) ^ 4) - r ^ 2 := by
    have hdiff : S2 ^ 2 - S1 ^ 2 = H * (3 * U1 ^ 2 + 3 * U1 * H + H ^ 2 + a * (Z1 * Z2) ^ 4) := by
      rw [hS2, hS1]; dsimp only [H]; ring
    calc 2 * r * S1 = (S2 ^ 2 - S1 ^ 2) - r ^ 2 := by dsimp only [r]; ring
      _ = H * (3 * U1 ^ 2 + 3 * U1 * H + H ^ 2 + a * (Z1 * Z2) ^ 4) - r ^ 2 := by rw [hdiff]
  calc Y3 ^ 2
      = r ^ 2 * (V - X3) ^ 2 - (2 * r * S1) * H ^ 3 * (V - X3) + H ^ 6 * S1 ^ 2 := by
          dsimp only [Y3]; ring
    _ = r ^ 2 * (V - X3) ^ 2 -
          (H * (3 * U1 ^ 2 + 3 * U1 * H + H ^ 2 + a * (Z1 * Z2) ^ 4) - r ^ 2) * H ^ 3 * (V - X3) +
          H ^ 6 * (U1 ^ 3 + a * U1 * (Z1 * Z2) ^ 4 + b * (Z1 * Z2) ^ 6) := by rw [h2rS1, hS1]
    _ = X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6 := by
          dsimp only [X3, V, Z3]; ring

end B13C_2
