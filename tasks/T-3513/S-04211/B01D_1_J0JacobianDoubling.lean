import Mathlib.Tactic.Ring

namespace B01D_1

def onJ0Jac {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + b * Z ^ 6

def j0DblX {R : Type*} [CommRing R] (X Y : R) : R :=
  (3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)

def j0DblY {R : Type*} [CommRing R] (X Y : R) : R :=
  (3 * X ^ 2) * (4 * X * Y ^ 2 - j0DblX X Y) - 8 * Y ^ 4

def j0DblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  2 * Y * Z

/-- Optimized `a = 0` Jacobian doubling preserves `Y^2 = X^3 + b*Z^6` over any `CommRing R`. -/
theorem j0_jac_double_on_curve {R : Type*} [CommRing R] (b X Y Z : R)
    (h : onJ0Jac b X Y Z) :
    onJ0Jac b (j0DblX X Y) (j0DblY X Y) (j0DblZ Y Z) := by
  unfold onJ0Jac at h ⊢
  unfold j0DblX j0DblY j0DblZ
  calc
    ((3 * X ^ 2) * (4 * X * Y ^ 2 - ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * Y ^ 4) ^ 2
        = (((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + b * (2 * Y * Z) ^ 6) +
          64 * Y ^ 6 * (Y ^ 2 - (X ^ 3 + b * Z ^ 6)) := by ring
    _ = (((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + b * (2 * Y * Z) ^ 6) +
        64 * Y ^ 6 * ((X ^ 3 + b * Z ^ 6) - (X ^ 3 + b * Z ^ 6)) := by rw [h]
    _ = ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 + b * (2 * Y * Z) ^ 6 := by ring

/-- Exact coordinate-level commutation of `a = 0` Jacobian doubling with the CM endomorphism
    `φ(X, Y, Z) = (w * X, Y, Z)` whenever `w^3 = 1`. -/
theorem j0_jac_double_phi_equiv {R : Type*} [CommRing R] (w X Y Z : R) (hw : w ^ 3 = 1) :
    j0DblX (w * X) Y = w * j0DblX X Y ∧
    j0DblY (w * X) Y = j0DblY X Y ∧
    j0DblZ Y Z = j0DblZ Y Z := by
  unfold j0DblX j0DblY j0DblZ
  refine ⟨?_, ?_, rfl⟩
  · have h : (3 * (w * X) ^ 2) ^ 2 - 2 * (4 * (w * X) * Y ^ 2) -
        w * ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2)) =
        9 * w * X ^ 4 * (w ^ 3 - 1) := by ring
    rw [hw, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h
  · have h : (3 * (w * X) ^ 2) * (4 * (w * X) * Y ^ 2 - ((3 * (w * X) ^ 2) ^ 2 - 2 * (4 * (w * X) * Y ^ 2))) -
        8 * Y ^ 4 -
        ((3 * X ^ 2) * (4 * X * Y ^ 2 - ((3 * X ^ 2) ^ 2 - 2 * (4 * X * Y ^ 2))) - 8 * Y ^ 4) =
        (36 * X ^ 3 * Y ^ 2 - 27 * X ^ 6 * (w ^ 3 + 1)) * (w ^ 3 - 1) := by ring
    rw [hw, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h

end B01D_1
