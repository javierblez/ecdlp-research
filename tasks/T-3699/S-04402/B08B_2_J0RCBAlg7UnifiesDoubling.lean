import Mathlib.Tactic.Ring

namespace B08B_2

def rcbAddX {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2) -
    3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)

def rcbAddY {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
    9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)

def rcbAddZ {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
    3 * X1 * X2 * (X1 * Y2 + X2 * Y1)

/-- Unified completeness: on `Y^2*Z = X^3 + b*Z^3`, RCB Algorithm 7 self-addition `rcbAdd(P, P)`
    equals RCB Algorithm 9 doubling coordinate-for-coordinate over every `CommRing R`. -/
theorem rcbAdd_self_eq_rcbDbl {R : Type*} [CommRing R] (b X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    rcbAddX b X Y Z X Y Z = 2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2) ∧
    rcbAddY b X Y Z X Y Z = Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 ∧
    rcbAddZ b X Y Z X Y Z = 8 * Y ^ 3 * Z := by
  unfold rcbAddX rcbAddY rcbAddZ
  have hx3 : X ^ 3 = Y ^ 2 * Z - b * Z ^ 3 := by
    have := congrArg (· - b * Z ^ 3) h
    simpa [add_sub_cancel_right] using this.symm
  refine ⟨by ring, ?_, ?_⟩
  · calc
      (Y * Y + 3 * b * Z * Z) * (Y * Y - 3 * b * Z * Z) + 9 * b * X * X * (X * Z + X * Z)
          = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * X ^ 3 := by ring
      _ = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * (Y ^ 2 * Z - b * Z ^ 3) := by rw [hx3]
      _ = Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 := by ring
  · calc
      (Y * Y + 3 * b * Z * Z) * (Y * Z + Y * Z) + 3 * X * X * (X * Y + X * Y)
          = 2 * Y * (Y ^ 2 * Z + 3 * b * Z ^ 3 + 3 * X ^ 3) := by ring
      _ = 2 * Y * (Y ^ 2 * Z + 3 * b * Z ^ 3 + 3 * (Y ^ 2 * Z - b * Z ^ 3)) := by rw [hx3]
      _ = 8 * Y ^ 3 * Z := by ring

/-- Exact CM endomorphism `φ(X, Y, Z) = (w*X, Y, Z)` (`w^3 = 1`) equivariance of RCB Algorithm 7:
    `rcbAdd(φ(P1), φ(P2)) = φ(rcbAdd(P1, P2))` identically over any `CommRing R`. -/
theorem rcbAdd_phi_equiv {R : Type*} [CommRing R] (b w X1 Y1 Z1 X2 Y2 Z2 : R)
    (hw : w ^ 3 = 1) :
    rcbAddX b (w * X1) Y1 Z1 (w * X2) Y2 Z2 = w * rcbAddX b X1 Y1 Z1 X2 Y2 Z2 ∧
    rcbAddY b (w * X1) Y1 Z1 (w * X2) Y2 Z2 = rcbAddY b X1 Y1 Z1 X2 Y2 Z2 ∧
    rcbAddZ b (w * X1) Y1 Z1 (w * X2) Y2 Z2 = rcbAddZ b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcbAddX rcbAddY rcbAddZ
  refine ⟨by ring, ?_, ?_⟩
  · calc
      (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
          9 * b * (w * X1) * (w * X2) * ((w * X1) * Z2 + (w * X2) * Z1)
          = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
            w ^ 3 * (9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)) := by ring
      _ = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
          1 * (9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)) := by rw [hw]
      _ = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
          9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1) := by ring
  · calc
      (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
          3 * (w * X1) * (w * X2) * ((w * X1) * Y2 + (w * X2) * Y1)
          = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
            w ^ 3 * (3 * X1 * X2 * (X1 * Y2 + X2 * Y1)) := by ring
      _ = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
          1 * (3 * X1 * X2 * (X1 * Y2 + X2 * Y1)) := by rw [hw]
      _ = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
          3 * X1 * X2 * (X1 * Y2 + X2 * Y1) := by ring

end B08B_2
