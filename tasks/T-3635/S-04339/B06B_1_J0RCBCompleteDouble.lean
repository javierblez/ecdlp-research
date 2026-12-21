import Mathlib.Tactic.Ring

namespace B06B_1

def onJ0Homog {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 + b * Z ^ 3

/-- Renes-Costello-Batina (EUROCRYPT 2016, Alg. 9) complete doubling coordinates for `j = 0`. -/
def rcbDblX {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)

def rcbDblY {R : Type*} [CommRing R] (b Y Z : R) : R :=
  (Y ^ 2 - 9 * b * Z ^ 2) * (Y ^ 2 + 3 * b * Z ^ 2) + 24 * b * Y ^ 2 * Z ^ 2

def rcbDblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  8 * Y ^ 3 * Z

/-- Exact curve preservation for Renes-Costello-Batina complete `a = 0` doubling over any `CommRing R`. -/
theorem rcb_j0_complete_double_on_curve {R : Type*} [CommRing R] (b X Y Z : R)
    (h : onJ0Homog b X Y Z) :
    onJ0Homog b (rcbDblX b X Y Z) (rcbDblY b Y Z) (rcbDblZ Y Z) := by
  unfold onJ0Homog at h ⊢
  unfold rcbDblX rcbDblY rcbDblZ
  have hx3 : X ^ 3 = Y ^ 2 * Z - b * Z ^ 3 := by
    have := congrArg (· - b * Z ^ 3) h
    simpa [add_sub_cancel_right] using this.symm
  calc
    ((Y ^ 2 - 9 * b * Z ^ 2) * (Y ^ 2 + 3 * b * Z ^ 2) + 24 * b * Y ^ 2 * Z ^ 2) ^ 2 * (8 * Y ^ 3 * Z)
        = 8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * (Y ^ 2 * Z - b * Z ^ 3) +
          b * (8 * Y ^ 3 * Z) ^ 3 := by ring
    _ = 8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * X ^ 3 + b * (8 * Y ^ 3 * Z) ^ 3 := by rw [← hx3]
    _ = (2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)) ^ 3 + b * (8 * Y ^ 3 * Z) ^ 3 := by ring

/-- Closed-form polynomial expansion of `rcbDblY`. -/
theorem rcb_j0_dblY_expanded {R : Type*} [CommRing R] (b Y Z : R) :
    rcbDblY b Y Z = Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 := by
  unfold rcbDblY
  ring

end B06B_1
