import Mathlib.Tactic.Ring

namespace B01A_1

/-- Short-Weierstrass curve equation in weighted Jacobian coordinates (X : Y : Z). -/
def onJacCurve {R : Type*} [CommRing R] (a b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6

/-- Weighted Jacobian projective rescaling (X, Y, Z) ↦ (u^2 X, u^3 Y, u Z) preserves the curve. -/
theorem jac_rescale_on_curve {R : Type*} [CommRing R] (a b X Y Z u : R)
    (h : onJacCurve a b X Y Z) :
    onJacCurve a b (u ^ 2 * X) (u ^ 3 * Y) (u * Z) := by
  unfold onJacCurve at h ⊢
  calc
    (u ^ 3 * Y) ^ 2 = u ^ 6 * Y ^ 2 := by ring
    _ = u ^ 6 * (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) := by rw [h]
    _ = (u ^ 2 * X) ^ 3 + a * (u ^ 2 * X) * (u * Z) ^ 4 + b * (u * Z) ^ 6 := by ring

/-- Standard Jacobian point doubling preserves Y^2 = X^3 + a*X*Z^4 + b*Z^6 over any CommRing. -/
theorem jac_double_on_curve {R : Type*} [CommRing R] (a b X Y Z : R)
    (h : onJacCurve a b X Y Z) :
    let M := 3 * X ^ 2 + a * Z ^ 4
    let S := 4 * X * Y ^ 2
    let X' := M ^ 2 - 2 * S
    let Y' := M * (S - X') - 8 * Y ^ 4
    let Z' := 2 * Y * Z
    onJacCurve a b X' Y' Z' := by
  unfold onJacCurve at h ⊢
  dsimp only
  calc
    ((3 * X ^ 2 + a * Z ^ 4) *
        (4 * X * Y ^ 2 - ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2))) -
      8 * Y ^ 4) ^ 2
        = (((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
            a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
            b * (2 * Y * Z) ^ 6) +
          64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)) := by ring
    _ = (((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
          a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
          b * (2 * Y * Z) ^ 6) +
        64 * Y ^ 6 * ((X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) -
          (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6)) := by rw [h]
    _ = ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
        a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
        b * (2 * Y * Z) ^ 6 := by ring

end B01A_1
