import Mathlib.Tactic

namespace ECDLP.R409J0

def onCurve {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 + b * Z ^ 3

def rcbAdd7 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let y3_0 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t0' := (t0 + t0) + t0
  let t2' := b3 * t2
  let z3_0 := t1 + t2'
  let t1' := t1 - t2'
  let y3_1 := b3 * y3_0
  let x3 := t3 * t1' - t4 * y3_1
  let y3 := t1' * z3_0 + y3_1 * t0'
  let z3 := z3_0 * t4 + t0' * t3
  (x3, y3, z3)

def rcbX3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2) -
    3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)

def rcbY3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 - 3 * b * Z1 * Z2) * (Y1 * Y2 + 3 * b * Z1 * Z2) +
    9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)

def rcbZ3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
    3 * X1 * X2 * (X1 * Y2 + X2 * Y1)

theorem rcbAdd7_eq_closed_form {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAdd7 b X1 Y1 Z1 X2 Y2 Z2 =
      (rcbX3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbY3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbZ3 b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcbAdd7 rcbX3 rcbY3 rcbZ3
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_comm {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAdd7 b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd7 b X2 Y2 Z2 X1 Y1 Z1 := by
  rw [rcbAdd7_eq_closed_form, rcbAdd7_eq_closed_form]
  unfold rcbX3 rcbY3 rcbZ3
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_scale_left {R : Type*} [CommRing R] (b s X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAdd7 b (s * X1) (s * Y1) (s * Z1) X2 Y2 Z2 =
      let p := rcbAdd7 b X1 Y1 Z1 X2 Y2 Z2
      (s ^ 2 * p.1, s ^ 2 * p.2.1, s ^ 2 * p.2.2) := by
  rw [rcbAdd7_eq_closed_form, rcbAdd7_eq_closed_form]
  unfold rcbX3 rcbY3 rcbZ3
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_scale_right {R : Type*} [CommRing R] (b s X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAdd7 b X1 Y1 Z1 (s * X2) (s * Y2) (s * Z2) =
      let p := rcbAdd7 b X1 Y1 Z1 X2 Y2 Z2
      (s ^ 2 * p.1, s ^ 2 * p.2.1, s ^ 2 * p.2.2) := by
  rw [rcbAdd7_eq_closed_form, rcbAdd7_eq_closed_form]
  unfold rcbX3 rcbY3 rcbZ3
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_zero_left {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAdd7 b 0 1 0 X Y Z = (Y * X, Y * Y, Y * Z) := by
  rw [rcbAdd7_eq_closed_form]
  unfold rcbX3 rcbY3 rcbZ3
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_zero_right {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAdd7 b X Y Z 0 1 0 = (Y * X, Y * Y, Y * Z) := by
  rw [rcbAdd7_comm]
  exact rcbAdd7_zero_left b X Y Z

theorem rcbAdd7_zero_zero {R : Type*} [CommRing R] (b : R) :
    rcbAdd7 b 0 1 0 0 1 0 = (0, 1, 0) := by
  rw [rcbAdd7_zero_left]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_neg {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAdd7 b X Y Z X (-Y) Z =
      (0, (Y ^ 2 + 3 * b * Z ^ 2) * (Y ^ 2 - 3 * b * Z ^ 2) + 18 * b * X ^ 3 * Z, 0) := by
  rw [rcbAdd7_eq_closed_form]
  unfold rcbX3 rcbY3 rcbZ3
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_dbl {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAdd7 b X Y Z X Y Z =
      (2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2),
       (Y ^ 2 - 3 * b * Z ^ 2) * (Y ^ 2 + 3 * b * Z ^ 2) + 18 * b * X ^ 3 * Z,
       2 * Y * Z * (Y ^ 2 + 3 * b * Z ^ 2) + 6 * X ^ 3 * Y) := by
  rw [rcbAdd7_eq_closed_form]
  unfold rcbX3 rcbY3 rcbZ3
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem rcbAdd7_on_curve {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : onCurve b X1 Y1 Z1) (h2 : onCurve b X2 Y2 Z2) :
    let p := rcbAdd7 b X1 Y1 Z1 X2 Y2 Z2
    onCurve b p.1 p.2.1 p.2.2 := by
  rw [rcbAdd7_eq_closed_form]
  unfold onCurve at h1 h2 ⊢
  dsimp only
  unfold rcbX3 rcbY3 rcbZ3
  linear_combination
    (27 * X1 ^ 3 * X2 ^ 3 * Y2 ^ 3 * b - 243 * X1 ^ 3 * X2 ^ 3 * Y2 * Z2 ^ 2 * b ^ 2 +
      81 * X1 ^ 2 * Y1 * X2 ^ 4 * Y2 ^ 2 * b - 243 * X1 ^ 2 * Y1 * X2 ^ 4 * Z2 ^ 2 * b ^ 2 -
      486 * X1 ^ 2 * Z1 * X2 ^ 4 * Y2 * Z2 * b ^ 2 + 81 * X1 * Y1 ^ 2 * X2 ^ 5 * Y2 * b -
      27 * X1 * Y1 ^ 2 * X2 ^ 2 * Y2 ^ 3 * Z2 * b - 81 * X1 * Y1 ^ 2 * X2 ^ 2 * Y2 * Z2 ^ 3 * b ^ 2 -
      486 * X1 * Y1 * Z1 * X2 ^ 5 * Z2 * b ^ 2 + 27 * X1 * Y1 * Z1 * X2 ^ 2 * Y2 ^ 4 * b -
      243 * X1 * Y1 * Z1 * X2 ^ 2 * Z2 ^ 4 * b ^ 3 - 243 * X1 * Z1 ^ 2 * X2 ^ 5 * Y2 * b ^ 2 +
      81 * X1 * Z1 ^ 2 * X2 ^ 2 * Y2 ^ 3 * Z2 * b ^ 2 + 243 * X1 * Z1 ^ 2 * X2 ^ 2 * Y2 * Z2 ^ 3 * b ^ 3 +
      27 * Y1 ^ 3 * X2 ^ 6 * b + Y1 ^ 3 * Y2 ^ 6 - 9 * Y1 ^ 3 * Y2 ^ 4 * Z2 ^ 2 * b +
      27 * Y1 ^ 3 * Y2 ^ 2 * Z2 ^ 4 * b ^ 2 - 27 * Y1 ^ 3 * Z2 ^ 6 * b ^ 3 +
      27 * Y1 ^ 2 * Z1 * X2 ^ 3 * Y2 ^ 3 * b - 243 * Y1 ^ 2 * Z1 * X2 ^ 3 * Y2 * Z2 ^ 2 * b ^ 2 -
      18 * Y1 ^ 2 * Z1 * Y2 ^ 5 * Z2 * b + 108 * Y1 ^ 2 * Z1 * Y2 ^ 3 * Z2 ^ 3 * b ^ 2 -
      162 * Y1 ^ 2 * Z1 * Y2 * Z2 ^ 5 * b ^ 3 - 243 * Y1 * Z1 ^ 2 * X2 ^ 6 * b ^ 2 +
      108 * Y1 * Z1 ^ 2 * Y2 ^ 4 * Z2 ^ 2 * b ^ 2 - 324 * Y1 * Z1 ^ 2 * Y2 ^ 2 * Z2 ^ 4 * b ^ 3 -
      27 * Z1 ^ 3 * X2 ^ 3 * Y2 ^ 3 * b ^ 2 + 243 * Z1 ^ 3 * X2 ^ 3 * Y2 * Z2 ^ 2 * b ^ 3 -
      216 * Z1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 * b ^ 3) * h1 +
    (27 * X1 ^ 2 * Y1 ^ 4 * X2 * Y2 * Z2 * b + 54 * X1 ^ 2 * Y1 ^ 3 * Z1 * X2 * Y2 ^ 2 * b -
      162 * X1 ^ 2 * Y1 ^ 3 * Z1 * X2 * Z2 ^ 2 * b ^ 2 - 486 * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 2 * X2 * Y2 * Z2 * b ^ 2 -
      162 * X1 ^ 2 * Y1 * Z1 ^ 3 * X2 * Y2 ^ 2 * b ^ 2 + 486 * X1 ^ 2 * Y1 * Z1 ^ 3 * X2 * Z2 ^ 2 * b ^ 3 +
      243 * X1 ^ 2 * Z1 ^ 4 * X2 * Y2 * Z2 * b ^ 3 + 81 * X1 * Y1 ^ 4 * Z1 * X2 ^ 2 * Y2 * b -
      486 * X1 * Y1 ^ 3 * Z1 ^ 2 * X2 ^ 2 * Z2 * b ^ 2 - 324 * X1 * Y1 ^ 2 * Z1 ^ 3 * X2 ^ 2 * Y2 * b ^ 2 +
      486 * X1 * Y1 * Z1 ^ 4 * X2 ^ 2 * Z2 * b ^ 3 + 243 * X1 * Z1 ^ 5 * X2 ^ 2 * Y2 * b ^ 3 +
      Y1 ^ 6 * Y2 ^ 3 + 27 * Y1 ^ 5 * Z1 * X2 ^ 3 * b + 9 * Y1 ^ 5 * Z1 * Y2 ^ 2 * Z2 * b -
      27 * Y1 ^ 5 * Z1 * Z2 ^ 3 * b ^ 2 + 18 * Y1 ^ 4 * Z1 ^ 2 * Y2 ^ 3 * b -
      135 * Y1 ^ 4 * Z1 ^ 2 * Y2 * Z2 ^ 2 * b ^ 2 - 270 * Y1 ^ 3 * Z1 ^ 3 * X2 ^ 3 * b ^ 2 -
      162 * Y1 ^ 3 * Z1 ^ 3 * Y2 ^ 2 * Z2 * b ^ 2 + 54 * Y1 ^ 3 * Z1 ^ 3 * Z2 ^ 3 * b ^ 3 -
      27 * Y1 ^ 2 * Z1 ^ 4 * Y2 ^ 3 * b ^ 2 + 162 * Y1 ^ 2 * Z1 ^ 4 * Y2 * Z2 ^ 2 * b ^ 3 +
      243 * Y1 * Z1 ^ 5 * X2 ^ 3 * b ^ 3 + 81 * Y1 * Z1 ^ 5 * Y2 ^ 2 * Z2 * b ^ 3 -
      243 * Y1 * Z1 ^ 5 * Z2 ^ 3 * b ^ 4 - 243 * Z1 ^ 6 * Y2 * Z2 ^ 2 * b ^ 4) * h2

theorem H1 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : onCurve b X1 Y1 Z1) (h2 : onCurve b X2 Y2 Z2) :
    let p := rcbAdd7 b X1 Y1 Z1 X2 Y2 Z2
    onCurve b p.1 p.2.1 p.2.2 ∧
      rcbAdd7 b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd7 b X2 Y2 Z2 X1 Y1 Z1 := by
  exact ⟨rcbAdd7_on_curve b X1 Y1 Z1 X2 Y2 Z2 h1 h2,
    rcbAdd7_comm b X1 Y1 Z1 X2 Y2 Z2⟩

end ECDLP.R409J0
