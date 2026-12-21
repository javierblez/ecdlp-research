import Mathlib.Tactic.Ring

namespace B20C_2

/-- Hisil-Wong-Carter-Dawson (ASIACRYPT 2008) dedicated `a = -1` 8M extended Twisted Edwards
    addition (`add-2008-hwcd-3`, used in Ed25519) on `(X, Y, Z, T)` with `X*Y = Z*T`. -/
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

/-- HWCD (2008) Extended Twisted Edwards Auxiliary Invariant, Curve Closure, Commutativity, and
    Identity Law over ANY `CommRing R`:
    1. `X3 * Y3 = Z3 * T3` identically (zero hypotheses!).
    2. Whenever `(X1, Y1, Z1, T1)` and `(X2, Y2, Z2, T2)` lie on `-X^2*Z^2 + Y^2*Z^2 = Z^4 + d*X^2*Y^2`
       with `X_i*Y_i = Z_i*T_i`, `(Z1*Z2)^4 * (-X3^2*Z3^2 + Y3^2*Z3^2 - (Z3^4 + d*X3^2*Y3^2)) = 0`!
    3. Exact commutativity `hwcdAdd P Q = hwcdAdd Q P` and identity `hwcdAdd (0,1,1,0) Q = 4*Z2*Q`. -/
theorem hwcd_extended_edwards_laws {R : Type*} [CommRing R]
    (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R)
    (hT1 : Z1 * T1 = X1 * Y1) (hT2 : Z2 * T2 = X2 * Y2)
    (hC1 : (Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)
    (hC2 : (Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2 = Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2) :
    let P3 := hwcdAdd d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    (P3.1 * P3.2.1 = P3.2.2.1 * P3.2.2.2) ∧
    ((Z1 * Z2) ^ 4 * (-P3.1 ^ 2 * P3.2.2.1 ^ 2 + P3.2.1 ^ 2 * P3.2.2.1 ^ 2 -
      (P3.2.2.1 ^ 4 + d * P3.1 ^ 2 * P3.2.1 ^ 2)) = 0) ∧
    (hwcdAdd d X1 Y1 Z1 T1 X2 Y2 Z2 T2 = hwcdAdd d X2 Y2 Z2 T2 X1 Y1 Z1 T1) ∧
    (hwcdAdd d 0 1 1 0 X2 Y2 Z2 T2 = (4 * Z2 * X2, 4 * Z2 * Y2, 4 * Z2 * Z2, 4 * X2 * Y2)) := by
  dsimp only
  refine ⟨by unfold hwcdAdd; ring, ?_, ?_, ?_⟩
  · unfold hwcdAdd; dsimp only
    set E := (Y1 + X1) * (Y2 + X2) - (Y1 - X1) * (Y2 - X2)
    set H := (Y1 + X1) * (Y2 + X2) + (Y1 - X1) * (Y2 - X2)
    set F := 2 * Z1 * Z2 - 2 * d * T1 * T2
    set G := 2 * Z1 * Z2 + 2 * d * T1 * T2
    have hZFG : (Z1 * Z2) ^ 4 * (-(E * F) ^ 2 * (F * G) ^ 2 + (G * H) ^ 2 * (F * G) ^ 2 -
        ((F * G) ^ 4 + d * (E * F) ^ 2 * (G * H) ^ 2)) =
        F ^ 2 * G ^ 2 * ((Z1 * Z2) ^ 2 * ((Z1 * Z2 * G) ^ 2 * H ^ 2 - E ^ 2 * (Z1 * Z2 * F) ^ 2) -
          (Z1 * Z2 * F) ^ 2 * (Z1 * Z2 * G) ^ 2 - d * (Z1 * Z2) ^ 4 * E ^ 2 * H ^ 2) := by
      ring
    have hZF : Z1 * Z2 * F = 2 * Z1 ^ 2 * Z2 ^ 2 - 2 * d * X1 * Y1 * X2 * Y2 := by
      calc Z1 * Z2 * (2 * Z1 * Z2 - 2 * d * T1 * T2)
          = 2 * Z1 ^ 2 * Z2 ^ 2 - 2 * d * (Z1 * T1) * (Z2 * T2) := by ring
        _ = 2 * Z1 ^ 2 * Z2 ^ 2 - 2 * d * (X1 * Y1) * (X2 * Y2) := by rw [hT1, hT2]
        _ = 2 * Z1 ^ 2 * Z2 ^ 2 - 2 * d * X1 * Y1 * X2 * Y2 := by ring
    have hZG : Z1 * Z2 * G = 2 * Z1 ^ 2 * Z2 ^ 2 + 2 * d * X1 * Y1 * X2 * Y2 := by
      calc Z1 * Z2 * (2 * Z1 * Z2 + 2 * d * T1 * T2)
          = 2 * Z1 ^ 2 * Z2 ^ 2 + 2 * d * (Z1 * T1) * (Z2 * T2) := by ring
        _ = 2 * Z1 ^ 2 * Z2 ^ 2 + 2 * d * (X1 * Y1) * (X2 * Y2) := by rw [hT1, hT2]
        _ = 2 * Z1 ^ 2 * Z2 ^ 2 + 2 * d * X1 * Y1 * X2 * Y2 := by ring
    rw [hZFG, hZF, hZG]
    have hmiracle :
        (Z1 * Z2) ^ 2 * ((2 * Z1 ^ 2 * Z2 ^ 2 + 2 * d * X1 * Y1 * X2 * Y2) ^ 2 * H ^ 2 -
          E ^ 2 * (2 * Z1 ^ 2 * Z2 ^ 2 - 2 * d * X1 * Y1 * X2 * Y2) ^ 2) -
        (2 * Z1 ^ 2 * Z2 ^ 2 - 2 * d * X1 * Y1 * X2 * Y2) ^ 2 *
          (2 * Z1 ^ 2 * Z2 ^ 2 + 2 * d * X1 * Y1 * X2 * Y2) ^ 2 -
        d * (Z1 * Z2) ^ 4 * E ^ 2 * H ^ 2 =
        16 * ((Z1 ^ 4 * Z2 ^ 4 + d ^ 2 * X1 ^ 2 * Y1 ^ 2 * X2 ^ 2 * Y2 ^ 2) *
              ((Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2) * ((Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2) -
              d * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 4 * ((Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2) ^ 2 -
              d * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 4 * ((Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2) ^ 2 -
              (Z1 ^ 4 * Z2 ^ 4 - d ^ 2 * X1 ^ 2 * Y1 ^ 2 * X2 ^ 2 * Y2 ^ 2) ^ 2) := by
      simp only [E, H]; ring
    rw [hmiracle, hC1, hC2]
    ring
  · unfold hwcdAdd
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold hwcdAdd
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B20C_2
