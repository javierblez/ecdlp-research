import Mathlib.Tactic.Ring

namespace B08B_1

/-- Renes-Costello-Batina (EUROCRYPT 2016, Alg. 7) complete addition coordinates for `j = 0`. -/
def rcbAddX {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2) -
    3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)

def rcbAddY {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
    9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)

def rcbAddZ {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
    3 * X1 * X2 * (X1 * Y2 + X2 * Y1)

/-- Exact coordinate-level commutativity of RCB Algorithm 7 complete addition. -/
theorem rcbAdd_comm {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAddX b X1 Y1 Z1 X2 Y2 Z2 = rcbAddX b X2 Y2 Z2 X1 Y1 Z1 ∧
    rcbAddY b X1 Y1 Z1 X2 Y2 Z2 = rcbAddY b X2 Y2 Z2 X1 Y1 Z1 ∧
    rcbAddZ b X1 Y1 Z1 X2 Y2 Z2 = rcbAddZ b X2 Y2 Z2 X1 Y1 Z1 := by
  unfold rcbAddX rcbAddY rcbAddZ
  refine ⟨by ring, by ring, by ring⟩

/-- Exact exception-free neutral-element law `O + P2 = P2`: adding `(0, Y1, 0)` to `(X2, Y2, Z2)`
    scales `(X2, Y2, Z2)` uniformly by `Y1^2 * Y2`. -/
theorem rcbAdd_infinity_left {R : Type*} [CommRing R] (b Y1 X2 Y2 Z2 : R) :
    rcbAddX b 0 Y1 0 X2 Y2 Z2 = (Y1 ^ 2 * Y2) * X2 ∧
    rcbAddY b 0 Y1 0 X2 Y2 Z2 = (Y1 ^ 2 * Y2) * Y2 ∧
    rcbAddZ b 0 Y1 0 X2 Y2 Z2 = (Y1 ^ 2 * Y2) * Z2 := by
  unfold rcbAddX rcbAddY rcbAddZ
  refine ⟨by ring, by ring, by ring⟩

/-- Exact exception-free inverse law `P + (-P) = O`: on `Y^2*Z = X^3 + b*Z^3`, adding
    `(X, Y, Z)` and `(X, -Y, Z)` yields `(0, Y^4 + 18*b*Y^2*Z^2 - 27*b^2*Z^4, 0) = O`. -/
theorem rcbAdd_inverse_eq_O {R : Type*} [CommRing R] (b X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    rcbAddX b X Y Z X (-Y) Z = 0 ∧
    rcbAddY b X Y Z X (-Y) Z = Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 ∧
    rcbAddZ b X Y Z X (-Y) Z = 0 := by
  unfold rcbAddX rcbAddY rcbAddZ
  have hx3 : X ^ 3 = Y ^ 2 * Z - b * Z ^ 3 := by
    have := congrArg (· - b * Z ^ 3) h
    simpa [add_sub_cancel_right] using this.symm
  refine ⟨by ring, ?_, by ring⟩
  calc
    (Y * -Y + 3 * b * Z * Z) * (Y * -Y - 3 * b * Z * Z) + 9 * b * X * X * (X * Z + X * Z)
        = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * X ^ 3 := by ring
    _ = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * (Y ^ 2 * Z - b * Z ^ 3) := by rw [hx3]
    _ = Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 := by ring

end B08B_1
