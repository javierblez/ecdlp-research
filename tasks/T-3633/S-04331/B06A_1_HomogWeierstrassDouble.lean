import Mathlib.Tactic.Ring

namespace B06A_1

/-- Standard homogeneous projective short-Weierstrass curve `Y^2*Z = X^3 + a*X*Z^2 + b*Z^3`. -/
def onHomogSW {R : Type*} [CommRing R] (a b X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3

/-- Division-free homogeneous projective doubling preserves `Y^2*Z = X^3 + a*X*Z^2 + b*Z^3`
    over every `CommRing R`. -/
theorem homog_sw_double_on_curve {R : Type*} [CommRing R] (a b X Y Z : R)
    (hc : onHomogSW a b X Y Z) :
    let w := 3 * X ^ 2 + a * Z ^ 2
    let s := Y * Z
    let B := X * Y * s
    let h := w ^ 2 - 8 * B
    let X' := 2 * h * s
    let Y' := w * (4 * B - h) - 8 * Y ^ 2 * s ^ 2
    let Z' := 8 * s ^ 3
    onHomogSW a b X' Y' Z' := by
  unfold onHomogSW at hc ⊢
  dsimp only
  set w := 3 * X ^ 2 + a * Z ^ 2
  set s := Y * Z
  set B := X * Y * s
  set h := w ^ 2 - 8 * B
  set X' := 2 * h * s
  set Y' := w * (4 * B - h) - 8 * Y ^ 2 * s ^ 2
  set Z' := 8 * s ^ 3
  calc
    Y' ^ 2 * Z'
        = (X' ^ 3 + a * X' * Z' ^ 2 + b * Z' ^ 3) +
          512 * Y ^ 9 * Z ^ 6 * (Y ^ 2 * Z - (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)) := by ring
    _ = (X' ^ 3 + a * X' * Z' ^ 2 + b * Z' ^ 3) +
        512 * Y ^ 9 * Z ^ 6 * ((X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) -
          (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)) := by rw [hc]
    _ = X' ^ 3 + a * X' * Z' ^ 2 + b * Z' ^ 3 := by ring

end B06A_1
