import Mathlib.Tactic.Ring

namespace B06A_2

def onHomogSW {R : Type*} [CommRing R] (a b X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3

/-- Homogeneous projective scaling `(X, Y, Z) ↦ (u*X, u*Y, u*Z)` preserves `onHomogSW`. -/
theorem homog_sw_scale_on_curve {R : Type*} [CommRing R] (a b X Y Z u : R)
    (h : onHomogSW a b X Y Z) :
    onHomogSW a b (u * X) (u * Y) (u * Z) := by
  unfold onHomogSW at h ⊢
  calc
    (u * Y) ^ 2 * (u * Z) = u ^ 3 * (Y ^ 2 * Z) := by ring
    _ = u ^ 3 * (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) := by rw [h]
    _ = (u * X) ^ 3 + a * (u * X) * (u * Z) ^ 2 + b * (u * Z) ^ 3 := by ring

/-- Point negation `(X, Y, Z) ↦ (X, -Y, Z)` preserves `onHomogSW`, and doubling commutes
    projectively with negation via scaling factor `u = -1`: `dbl(X, -Y, Z) = (-X', Y', -Z')`. -/
theorem homog_sw_neg_and_dbl_equiv {R : Type*} [CommRing R] (a b X Y Z : R)
    (hc : onHomogSW a b X Y Z) :
    onHomogSW a b X (-Y) Z ∧
    (let w := 3 * X ^ 2 + a * Z ^ 2
     let s := Y * Z
     let B := X * Y * s
     let h := w ^ 2 - 8 * B
     let sn := (-Y) * Z
     let Bn := X * (-Y) * sn
     let hn := w ^ 2 - 8 * Bn
     2 * hn * sn = -(2 * h * s) ∧
     w * (4 * Bn - hn) - 8 * (-Y) ^ 2 * sn ^ 2 = w * (4 * B - h) - 8 * Y ^ 2 * s ^ 2 ∧
     8 * sn ^ 3 = -(8 * s ^ 3)) := by
  unfold onHomogSW at hc ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (-Y) ^ 2 * Z = Y ^ 2 * Z := by ring
      _ = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3 := hc
  · ring
  · ring
  · ring

end B06A_2
