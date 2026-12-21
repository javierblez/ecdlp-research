import Mathlib

namespace EcdlpJacobianMixed

theorem mixed_add_preserves_curve (R : Type*) [CommRing R]
    (b X1 Y1 Z1 x2 y2 : R)
    (h1 : Y1^2 = X1^3 + b * Z1^6)
    (h2 : y2^2 = x2^3 + b) :
    let U2 := x2 * Z1^2
    let S2 := y2 * Z1^3
    let H := U2 - X1
    let Rr := S2 - Y1
    let X3 := Rr^2 - H^3 - 2 * X1 * H^2
    let Y3 := Rr * (X1 * H^2 - X3) - Y1 * H^3
    let Z3 := Z1 * H
    Y3^2 = X3^3 + b * Z3^6 := by
  dsimp only
  set u : R := x2 * Z1^2 with hu
  set v : R := y2 * Z1^3 with hv
  set H : R := u - X1 with hH
  set Rr : R := v - Y1 with hR
  set X3 : R := Rr^2 - H^3 - 2 * X1 * H^2 with hX3
  set Y3 : R := Rr * (X1 * H^2 - X3) - Y1 * H^3 with hY3
  set Z3 : R := Z1 * H with hZ3
  have hE1 : Y1^2 - X1^3 - b * Z1^6 = 0 := by
    rw [h1]
    ring
  have hE2 : v^2 - u^3 - b * Z1^6 = 0 := by
    have hvv : v^2 = y2^2 * Z1^6 := by
      rw [hv]
      ring
    have huu : u^3 = x2^3 * Z1^6 := by
      rw [hu]
      ring
    rw [hvv, huu, h2]
    ring
  have hF : Y3^2 - X3^3 - b * Z3^6 =
      H^3 * ((Y1^2 - X1^3 - b * Z1^6) * (H^3 + (X1 * H^2 - X3))
             - (v^2 - u^3 - b * Z1^6) * (X1 * H^2 - X3)) := by
    simp only [hX3, hY3, hZ3, hH, hR, hu, hv]
    ring
  have hmain : Y3^2 - (X3^3 + b * Z3^6) = 0 := by
    have hzero : Y3^2 - X3^3 - b * Z3^6 = 0 := by
      rw [hF, hE1, hE2]
      ring
    linear_combination hzero
  exact sub_eq_zero.mp hmain

end EcdlpJacobianMixed
