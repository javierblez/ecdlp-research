import Mathlib.Tactic.Ring

namespace B09A_1

/-- Hisil-Wong-Carter-Dawson (ASIACRYPT 2008) unified addition in extended twisted Edwards
    coordinates `(X : Y : Z : T)` with `a = -1` (Ed25519) and `X*Y = Z*T`. -/
def hwcdAdd {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) : R × R × R × R :=
  let A := (Y1 - X1) * (Y2 - X2)
  let B := (Y1 + X1) * (Y2 + X2)
  let C := 2 * d * T1 * T2
  let D := 2 * Z1 * Z2
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  (E * F, G * H, F * G, E * H)

/-- Unconditional preservation of the extended invariant `X3 * Y3 = Z3 * T3` over any `CommRing R`. -/
theorem hwcdAdd_invariant {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) :
    let res := hwcdAdd d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    res.1 * res.2.1 = res.2.2.1 * res.2.2.2 := by
  unfold hwcdAdd
  dsimp only
  ring

/-- Exact neutral-element law `(0, Z1, Z1, 0) + P2 = (4*Z1^2*Z2) • P2` when `X2*Y2 = Z2*T2`. -/
theorem hwcdAdd_neutral_left {R : Type*} [CommRing R] (d Z1 X2 Y2 Z2 T2 : R)
    (hT2 : X2 * Y2 = Z2 * T2) :
    hwcdAdd d 0 Z1 Z1 0 X2 Y2 Z2 T2 =
      (4 * Z1 ^ 2 * Z2 * X2, 4 * Z1 ^ 2 * Z2 * Y2,
       4 * Z1 ^ 2 * Z2 * Z2, 4 * Z1 ^ 2 * Z2 * T2) := by
  unfold hwcdAdd
  dsimp only
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, ?_⟩
  calc
    ((Z1 + 0) * (Y2 + X2) - (Z1 - 0) * (Y2 - X2)) * ((Z1 + 0) * (Y2 + X2) + (Z1 - 0) * (Y2 - X2))
        = 4 * Z1 ^ 2 * (X2 * Y2) := by ring
    _ = 4 * Z1 ^ 2 * (Z2 * T2) := by rw [hT2]
    _ = 4 * Z1 ^ 2 * Z2 * T2 := by ring

/-- Exact inverse cancellation `P + (-P) = (0 : 1 : 1 : 0)`: on `(-X^2 + Y^2)*Z^2 = Z^4 + d*X^2*Y^2`
    with `X*Y = Z*T`, adding `(X, Y, Z, T)` and `(-X, Y, Z, -T)` yields `X3 = 0`, `T3 = 0`,
    and `Z^2 * Y3 = Z^2 * Z3`. -/
theorem hwcdAdd_inverse_eq_O {R : Type*} [CommRing R] (d X Y Z T : R)
    (hT : X * Y = Z * T)
    (hC : (-X ^ 2 + Y ^ 2) * Z ^ 2 = Z ^ 4 + d * X ^ 2 * Y ^ 2) :
    let res := hwcdAdd d X Y Z T (-X) Y Z (-T)
    res.1 = 0 ∧ res.2.2.2 = 0 ∧ Z ^ 2 * res.2.1 = Z ^ 2 * res.2.2.1 := by
  unfold hwcdAdd
  dsimp only
  have hXY2 : X ^ 2 * Y ^ 2 = Z ^ 2 * T ^ 2 := by
    calc X ^ 2 * Y ^ 2 = (X * Y) ^ 2 := by ring
      _ = (Z * T) ^ 2 := by rw [hT]
      _ = Z ^ 2 * T ^ 2 := by ring
  have hC' : (Y ^ 2 - X ^ 2) * Z ^ 2 = Z ^ 4 + d * Z ^ 2 * T ^ 2 := by
    calc (Y ^ 2 - X ^ 2) * Z ^ 2 = (-X ^ 2 + Y ^ 2) * Z ^ 2 := by ring
      _ = Z ^ 4 + d * X ^ 2 * Y ^ 2 := hC
      _ = Z ^ 4 + d * (X ^ 2 * Y ^ 2) := by ring
      _ = Z ^ 4 + d * (Z ^ 2 * T ^ 2) := by rw [hXY2]
      _ = Z ^ 4 + d * Z ^ 2 * T ^ 2 := by ring
  refine ⟨by ring, by ring, ?_⟩
  calc
    Z ^ 2 * ((2 * Z * Z + 2 * d * T * -T) *
        ((Y + X) * (Y + -X) + (Y - X) * (Y - -X)))
        = (2 * Z ^ 2 - 2 * d * T ^ 2) * (2 * ((Y ^ 2 - X ^ 2) * Z ^ 2)) := by ring
    _ = (2 * Z ^ 2 - 2 * d * T ^ 2) * (2 * (Z ^ 4 + d * Z ^ 2 * T ^ 2)) := by rw [hC']
    _ = Z ^ 2 * ((2 * Z * Z - 2 * d * T * -T) * (2 * Z * Z + 2 * d * T * -T)) := by ring

end B09A_1
