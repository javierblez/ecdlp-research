import Mathlib

namespace J0RCB

/-- Renes-Costello-Batina Algorithm 7 complete projective addition coordinates
for `j = 0` (`a = 0`) curves `Y^2 Z = X^3 + b Z^3`. -/
def rcbAddX {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2) -
    3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)

def rcbAddY {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
    9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)

def rcbAddZ {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
    3 * X1 * X2 * (X1 * Y2 + X2 * Y1)

def rcbAdd {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  (rcbAddX b X1 Y1 Z1 X2 Y2 Z2,
   rcbAddY b X1 Y1 Z1 X2 Y2 Z2,
   rcbAddZ b X1 Y1 Z1 X2 Y2 Z2)

/-- Exact coordinate formula for RCB Algorithm 9 doubling on `j = 0` curves. -/
def rcbDoubleX {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)

def rcbDoubleY {R : Type*} [CommRing R] (b _X Y Z : R) : R :=
  Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4

def rcbDoubleZ {R : Type*} [CommRing R] (_b _X Y Z : R) : R :=
  8 * Y ^ 3 * Z

theorem rcb_add_comm {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAdd b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd b X2 Y2 Z2 X1 Y1 Z1 := by
  unfold rcbAdd rcbAddX rcbAddY rcbAddZ
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem rcb_add_zero_left {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAdd b 0 1 0 X Y Z = (Y * X, Y * Y, Y * Z) := by
  unfold rcbAdd rcbAddX rcbAddY rcbAddZ
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem rcb_add_zero_right {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAdd b X Y Z 0 1 0 = (Y * X, Y * Y, Y * Z) := by
  rw [rcb_add_comm]
  exact rcb_add_zero_left b X Y Z

theorem rcb_add_neg {R : Type*} [CommRing R] (b X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    (rcbAdd b X Y Z X (-Y) Z).1 = 0 ∧
    (rcbAdd b X Y Z X (-Y) Z).2.1 =
      Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 ∧
    (rcbAdd b X Y Z X (-Y) Z).2.2 = 0 := by
  have hx3 : X ^ 3 = Y ^ 2 * Z - b * Z ^ 3 := by
    have := congrArg (· - b * Z ^ 3) h
    simpa [add_sub_cancel_right] using this.symm
  unfold rcbAdd rcbAddX rcbAddY rcbAddZ
  refine ⟨by ring, ?_, by ring⟩
  calc
    (Y * -Y + 3 * b * Z * Z) * (Y * -Y - 3 * b * Z * Z) +
        9 * b * X * X * (X * Z + X * Z)
        = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * X ^ 3 := by ring
    _ = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * (Y ^ 2 * Z - b * Z ^ 3) := by rw [hx3]
    _ = Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 := by ring

theorem rcb_add_double {R : Type*} [CommRing R] (b X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    rcbAdd b X Y Z X Y Z =
      (rcbDoubleX b X Y Z, rcbDoubleY b X Y Z, rcbDoubleZ b X Y Z) := by
  unfold rcbAdd rcbAddX rcbAddY rcbAddZ rcbDoubleX rcbDoubleY rcbDoubleZ
  have hx3 : X ^ 3 = Y ^ 2 * Z - b * Z ^ 3 := by
    have := congrArg (· - b * Z ^ 3) h
    simpa [add_sub_cancel_right] using this.symm
  apply Prod.ext
  · ring
  · apply Prod.ext
    · calc
        (Y * Y + 3 * b * Z * Z) * (Y * Y - 3 * b * Z * Z) +
            9 * b * X * X * (X * Z + X * Z)
            = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * X ^ 3 := by ring
        _ = Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * Z * (Y ^ 2 * Z - b * Z ^ 3) := by rw [hx3]
        _ = Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4 := by ring
    · calc
        (Y * Y + 3 * b * Z * Z) * (Y * Z + Y * Z) +
            3 * X * X * (X * Y + X * Y)
            = 2 * Y * (Y ^ 2 * Z + 3 * b * Z ^ 3 + 3 * X ^ 3) := by ring
        _ = 2 * Y * (Y ^ 2 * Z + 3 * b * Z ^ 3 + 3 * (Y ^ 2 * Z - b * Z ^ 3)) := by rw [hx3]
        _ = 8 * Y ^ 3 * Z := by ring

theorem rcb_double_curve_identity {R : Type*} [CommRing R] (b X Y Z : R) :
    (rcbDoubleY b X Y Z) ^ 2 * rcbDoubleZ b X Y Z -
        ((rcbDoubleX b X Y Z) ^ 3 + b * (rcbDoubleZ b X Y Z) ^ 3) =
      8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 *
        (Y ^ 2 * Z - X ^ 3 - b * Z ^ 3) := by
  unfold rcbDoubleX rcbDoubleY rcbDoubleZ
  ring

theorem rcb_double_on_curve {R : Type*} [CommRing R] (b X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    let P3 := rcbAdd b X Y Z X Y Z
    P3.2.1 ^ 2 * P3.2.2 = P3.1 ^ 3 + b * P3.2.2 ^ 3 := by
  dsimp only
  rw [rcb_add_double b X Y Z h]
  unfold rcbDoubleX rcbDoubleY rcbDoubleZ
  have hid := rcb_double_curve_identity b X Y Z
  unfold rcbDoubleX rcbDoubleY rcbDoubleZ at hid
  have hz : Y ^ 2 * Z - X ^ 3 - b * Z ^ 3 = 0 := by rw [h]; ring
  rw [hz, mul_zero] at hid
  exact sub_eq_zero.mp hid

theorem rcb_cm_equivariance_eq {R : Type*} [CommRing R]
    (b β X1 Y1 Z1 X2 Y2 Z2 : R) (hβ : β ^ 3 = 1) :
    rcbAdd b (β * X1) Y1 Z1 (β * X2) Y2 Z2 =
      (β * (rcbAdd b X1 Y1 Z1 X2 Y2 Z2).1,
       (rcbAdd b X1 Y1 Z1 X2 Y2 Z2).2.1,
       (rcbAdd b X1 Y1 Z1 X2 Y2 Z2).2.2) := by
  unfold rcbAdd rcbAddX rcbAddY rcbAddZ
  apply Prod.ext
  · ring
  · apply Prod.ext
    · calc
        (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
            9 * b * (β * X1) * (β * X2) * ((β * X1) * Z2 + (β * X2) * Z1)
            = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
              β ^ 3 * (9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)) := by ring
        _ = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
            9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1) := by rw [hβ]; ring
    · calc
        (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
            3 * (β * X1) * (β * X2) * ((β * X1) * Y2 + (β * X2) * Y1)
            = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
              β ^ 3 * (3 * X1 * X2 * (X1 * Y2 + X2 * Y1)) := by ring
        _ = (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
            3 * X1 * X2 * (X1 * Y2 + X2 * Y1) := by rw [hβ]; ring

theorem rcb_cm_equivariance_mod {p : ℕ} [Fact p.Prime] (b ω : ℤ)
    (hω : (p : ℤ) ∣ ω ^ 3 - 1)
    (X1 Y1 Z1 X2 Y2 Z2 : ZMod p) :
    rcbAdd (b : ZMod p) ((ω : ZMod p) * X1) Y1 Z1
        ((ω : ZMod p) * X2) Y2 Z2 =
      ((ω : ZMod p) * (rcbAdd (b : ZMod p) X1 Y1 Z1 X2 Y2 Z2).1,
       (rcbAdd (b : ZMod p) X1 Y1 Z1 X2 Y2 Z2).2.1,
       (rcbAdd (b : ZMod p) X1 Y1 Z1 X2 Y2 Z2).2.2) := by
  apply rcb_cm_equivariance_eq
  rcases hω with ⟨k, hk⟩
  have hcast : (((ω ^ 3 - 1 : ℤ) : ZMod p)) = 0 := by
    rw [hk]
    simp
  have hpow : (ω : ZMod p) ^ 3 - 1 = 0 := by
    simpa using hcast
  exact sub_eq_zero.mp hpow

end J0RCB
