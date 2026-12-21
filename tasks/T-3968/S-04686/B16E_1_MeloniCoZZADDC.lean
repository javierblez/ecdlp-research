import Mathlib.Tactic.Ring

namespace B16E_1

def jacRes {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)

/-- Meloni (2007) Co-Z Jacobian conjugate addition (`ZADDC`) over ANY `CommRing R` and ANY
    short-Weierstrass curve `Y^2 = X^3 + a*X*Z^4 + b*Z^6`:
    given `P = (X1, Y1, Z)` and `Q = (X2, Y2, Z)` sharing `Z`, proves the exact ideal identities
    `E(P+Q) = d^6*E(P) + (B - X3)*d^3*(E(P) - E(Q))` and `E(P-Q) = d^6*E(P) + (B - X3m)*d^3*(E(P) - E(Q))`,
    so `P + Q`, `P - Q`, and rescaled `P' = (B, F, Z3)` ALL lie on the curve with shared `Z3 = Z*(X2 - X1)`. -/
theorem meloni_coz_zaddc_preserves_curve {R : Type*} [CommRing R]
    (a b X1 Y1 X2 Y2 Z : R)
    (h1 : jacRes a b X1 Y1 Z = 0) (h2 : jacRes a b X2 Y2 Z = 0) :
    let d := X2 - X1
    let A := d ^ 2
    let B := X1 * A
    let C := X2 * A
    let D := (Y2 - Y1) ^ 2
    let E := (Y2 + Y1) ^ 2
    let F := Y1 * (C - B)
    let Z3 := Z * d
    let X3 := D - B - C
    let Y3 := (Y2 - Y1) * (B - X3) - F
    let X3m := E - B - C
    let Y3m := -(Y2 + Y1) * (B - X3m) - F
    jacRes a b X3 Y3 Z3 = 0 ∧
    jacRes a b X3m Y3m Z3 = 0 ∧
    jacRes a b B F Z3 = 0 ∧
    (B = X1 * d ^ 2 ∧ F = Y1 * d ^ 3) := by
  dsimp only
  have hid_add :
      jacRes a b ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)
        ((Y2 - Y1) * (X1 * (X2 - X1) ^ 2 - ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)) -
          Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2))
        (Z * (X2 - X1)) =
      (X2 - X1) ^ 6 * jacRes a b X1 Y1 Z +
      (X1 * (X2 - X1) ^ 2 - ((Y2 - Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)) *
        (X2 - X1) ^ 3 * (jacRes a b X1 Y1 Z - jacRes a b X2 Y2 Z) := by
    unfold jacRes; ring
  have hid_sub :
      jacRes a b ((Y2 + Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)
        (-(Y2 + Y1) * (X1 * (X2 - X1) ^ 2 - ((Y2 + Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)) -
          Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2))
        (Z * (X2 - X1)) =
      (X2 - X1) ^ 6 * jacRes a b X1 Y1 Z +
      (X1 * (X2 - X1) ^ 2 - ((Y2 + Y1) ^ 2 - X1 * (X2 - X1) ^ 2 - X2 * (X2 - X1) ^ 2)) *
        (X2 - X1) ^ 3 * (jacRes a b X1 Y1 Z - jacRes a b X2 Y2 Z) := by
    unfold jacRes; ring
  have hid_P :
      jacRes a b (X1 * (X2 - X1) ^ 2) (Y1 * (X2 * (X2 - X1) ^ 2 - X1 * (X2 - X1) ^ 2)) (Z * (X2 - X1)) =
      (X2 - X1) ^ 6 * jacRes a b X1 Y1 Z := by
    unfold jacRes; ring
  refine ⟨?_, ?_, ?_, ⟨by ring, by ring⟩⟩
  · rw [hid_add, h1, h2]; ring
  · rw [hid_sub, h1, h2]; ring
  · rw [hid_P, h1]; ring

end B16E_1
