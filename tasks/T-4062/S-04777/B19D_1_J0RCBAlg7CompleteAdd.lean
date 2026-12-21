import Mathlib.Tactic.Ring

namespace B19D_1

def j0ProjRes {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  Y ^ 2 * Z - (X ^ 3 + b * Z ^ 3)

/-- Renes-Costello-Batina (Eurocrypt 2016) Algorithm 7 exception-free complete projective addition
    for `j = 0` (`a = 0`) curves `Y^2*Z = X^3 + b*Z^3`. -/
def rcbJ0Add {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let t5 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let A := 3 * t0
  let B := b3 * t2
  let C := t1 - B
  let D := t1 + B
  let E := b3 * t5
  (t3 * C - t4 * E, D * C + E * A, t4 * D + t3 * A)

def rcbJ0Dbl {R : Type*} [CommRing R] (b X Y Z : R) : R × R × R :=
  let t0 := Y * Y
  let Z3a := 8 * t0
  let t1 := Y * Z
  let t2 := 3 * b * Z * Z
  let X3a := t2 * Z3a
  let Y3a := t0 + t2
  let Z3 := t1 * Z3a
  let t2b := t0 - 3 * t2
  (2 * X * Y * t2b, t2b * Y3a + X3a, Z3)

/-- FULL projective curve preservation of Renes-Costello-Batina (Eurocrypt 2016) Algorithm 7
    complete addition on `Y^2*Z = X^3 + b*Z^3` over ANY `CommRing R`. -/
theorem rcb_j0_alg7_preserves_curve {R : Type*} [CommRing R]
    (b X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : j0ProjRes b X1 Y1 Z1 = 0) (h2 : j0ProjRes b X2 Y2 Z2 = 0) :
    let P3 := rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2
    j0ProjRes b P3.1 P3.2.1 P3.2.2 = 0 := by
  dsimp only
  let Q1 : R :=
    (-1) * Y1 ^ 3 * Y2 ^ 6 + 18 * b * Y1 ^ 2 * Z1 * Y2 ^ 5 * Z2 - 27 * b * Y1 ^ 2 * Z1 * X2 ^ 3 * Y2 ^ 3 +
    9 * b * Y1 ^ 3 * Y2 ^ 4 * Z2 ^ 2 - 27 * b * Y1 ^ 3 * X2 ^ 6 - 27 * b * X1 * Y1 * Z1 * X2 ^ 2 * Y2 ^ 4 +
    27 * b * X1 * Y1 ^ 2 * X2 ^ 2 * Y2 ^ 3 * Z2 - 81 * b * X1 * Y1 ^ 2 * X2 ^ 5 * Y2 -
    81 * b * X1 ^ 2 * Y1 * X2 ^ 4 * Y2 ^ 2 - 27 * b * X1 ^ 3 * X2 ^ 3 * Y2 ^ 3 +
    27 * b ^ 2 * Z1 ^ 3 * X2 ^ 3 * Y2 ^ 3 - 108 * b ^ 2 * Y1 * Z1 ^ 2 * Y2 ^ 4 * Z2 ^ 2 +
    243 * b ^ 2 * Y1 * Z1 ^ 2 * X2 ^ 6 - 108 * b ^ 2 * Y1 ^ 2 * Z1 * Y2 ^ 3 * Z2 ^ 3 +
    243 * b ^ 2 * Y1 ^ 2 * Z1 * X2 ^ 3 * Y2 * Z2 ^ 2 - 27 * b ^ 2 * Y1 ^ 3 * Y2 ^ 2 * Z2 ^ 4 -
    81 * b ^ 2 * X1 * Z1 ^ 2 * X2 ^ 2 * Y2 ^ 3 * Z2 + 243 * b ^ 2 * X1 * Z1 ^ 2 * X2 ^ 5 * Y2 +
    486 * b ^ 2 * X1 * Y1 * Z1 * X2 ^ 5 * Z2 + 81 * b ^ 2 * X1 * Y1 ^ 2 * X2 ^ 2 * Y2 * Z2 ^ 3 +
    486 * b ^ 2 * X1 ^ 2 * Z1 * X2 ^ 4 * Y2 * Z2 + 243 * b ^ 2 * X1 ^ 2 * Y1 * X2 ^ 4 * Z2 ^ 2 +
    243 * b ^ 2 * X1 ^ 3 * X2 ^ 3 * Y2 * Z2 ^ 2 + 216 * b ^ 3 * Z1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 -
    243 * b ^ 3 * Z1 ^ 3 * X2 ^ 3 * Y2 * Z2 ^ 2 + 324 * b ^ 3 * Y1 * Z1 ^ 2 * Y2 ^ 2 * Z2 ^ 4 +
    162 * b ^ 3 * Y1 ^ 2 * Z1 * Y2 * Z2 ^ 5 + 27 * b ^ 3 * Y1 ^ 3 * Z2 ^ 6 -
    243 * b ^ 3 * X1 * Z1 ^ 2 * X2 ^ 2 * Y2 * Z2 ^ 3 + 243 * b ^ 3 * X1 * Y1 * Z1 * X2 ^ 2 * Z2 ^ 4
  let Q2 : R :=
    (-1) * Y1 ^ 6 * Y2 ^ 3 - 18 * b * Y1 ^ 4 * Z1 ^ 2 * Y2 ^ 3 - 9 * b * Y1 ^ 5 * Z1 * Y2 ^ 2 * Z2 -
    27 * b * Y1 ^ 5 * Z1 * X2 ^ 3 - 81 * b * X1 * Y1 ^ 4 * Z1 * X2 ^ 2 * Y2 -
    54 * b * X1 ^ 2 * Y1 ^ 3 * Z1 * X2 * Y2 ^ 2 - 27 * b * X1 ^ 2 * Y1 ^ 4 * X2 * Y2 * Z2 +
    27 * b ^ 2 * Y1 ^ 2 * Z1 ^ 4 * Y2 ^ 3 + 162 * b ^ 2 * Y1 ^ 3 * Z1 ^ 3 * Y2 ^ 2 * Z2 +
    270 * b ^ 2 * Y1 ^ 3 * Z1 ^ 3 * X2 ^ 3 + 135 * b ^ 2 * Y1 ^ 4 * Z1 ^ 2 * Y2 * Z2 ^ 2 +
    27 * b ^ 2 * Y1 ^ 5 * Z1 * Z2 ^ 3 + 324 * b ^ 2 * X1 * Y1 ^ 2 * Z1 ^ 3 * X2 ^ 2 * Y2 +
    486 * b ^ 2 * X1 * Y1 ^ 3 * Z1 ^ 2 * X2 ^ 2 * Z2 + 162 * b ^ 2 * X1 ^ 2 * Y1 * Z1 ^ 3 * X2 * Y2 ^ 2 +
    486 * b ^ 2 * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 2 * X2 * Y2 * Z2 + 162 * b ^ 2 * X1 ^ 2 * Y1 ^ 3 * Z1 * X2 * Z2 ^ 2 -
    81 * b ^ 3 * Y1 * Z1 ^ 5 * Y2 ^ 2 * Z2 - 243 * b ^ 3 * Y1 * Z1 ^ 5 * X2 ^ 3 -
    162 * b ^ 3 * Y1 ^ 2 * Z1 ^ 4 * Y2 * Z2 ^ 2 - 54 * b ^ 3 * Y1 ^ 3 * Z1 ^ 3 * Z2 ^ 3 -
    243 * b ^ 3 * X1 * Z1 ^ 5 * X2 ^ 2 * Y2 - 486 * b ^ 3 * X1 * Y1 * Z1 ^ 4 * X2 ^ 2 * Z2 -
    243 * b ^ 3 * X1 ^ 2 * Z1 ^ 4 * X2 * Y2 * Z2 - 486 * b ^ 3 * X1 ^ 2 * Y1 * Z1 ^ 3 * X2 * Z2 ^ 2 +
    243 * b ^ 4 * Z1 ^ 6 * Y2 * Z2 ^ 2 + 243 * b ^ 4 * Y1 * Z1 ^ 5 * Z2 ^ 3
  have hid :
      j0ProjRes b (rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2).1 (rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2).2.1
        (rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2).2.2 =
      (-Q1) * j0ProjRes b X1 Y1 Z1 + (-Q2) * j0ProjRes b X2 Y2 Z2 := by
    unfold j0ProjRes rcbJ0Add
    dsimp only [Q1, Q2]
    ring
  rw [hid, h1, h2]; ring

/-- Commutativity, exception-free identity/inverse laws, exact specialization `P + P = Alg9(P)`,
    and CM `φ`-equivariance (`β^3 = 1`) of RCB Algorithm 7 over ANY `CommRing R`. -/
theorem rcb_j0_alg7_group_and_cm_laws {R : Type*} [CommRing R]
    (b β X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : j0ProjRes b X1 Y1 Z1 = 0) (hβ : β ^ 3 = 1) :
    (rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2 = rcbJ0Add b X2 Y2 Z2 X1 Y1 Z1) ∧
    (rcbJ0Add b 0 1 0 X1 Y1 Z1 = (Y1 * X1, Y1 * Y1, Y1 * Z1)) ∧
    ((rcbJ0Add b X1 Y1 Z1 X1 (-Y1) Z1).1 = 0 ∧ (rcbJ0Add b X1 Y1 Z1 X1 (-Y1) Z1).2.2 = 0) ∧
    (rcbJ0Add b X1 Y1 Z1 X1 Y1 Z1 = rcbJ0Dbl b X1 Y1 Z1) ∧
    (rcbJ0Add b (β * X1) Y1 Z1 (β * X2) Y2 Z2 =
      (β * (rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2).1,
       (rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2).2.1,
       (rcbJ0Add b X1 Y1 Z1 X2 Y2 Z2).2.2)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold rcbJ0Add; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbJ0Add; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbJ0Add; dsimp only; ring
  · unfold rcbJ0Add; dsimp only; ring
  · have hX : (rcbJ0Add b X1 Y1 Z1 X1 Y1 Z1).1 = (rcbJ0Dbl b X1 Y1 Z1).1 := by
      unfold rcbJ0Add rcbJ0Dbl; ring
    have hY : (rcbJ0Add b X1 Y1 Z1 X1 Y1 Z1).2.1 - (rcbJ0Dbl b X1 Y1 Z1).2.1 =
        -18 * b * Z1 * j0ProjRes b X1 Y1 Z1 := by
      unfold rcbJ0Add rcbJ0Dbl j0ProjRes; ring
    have hZ : (rcbJ0Add b X1 Y1 Z1 X1 Y1 Z1).2.2 - (rcbJ0Dbl b X1 Y1 Z1).2.2 =
        -6 * Y1 * j0ProjRes b X1 Y1 Z1 := by
      unfold rcbJ0Add rcbJ0Dbl j0ProjRes; ring
    rw [h1] at hY hZ
    have hYeq : (rcbJ0Add b X1 Y1 Z1 X1 Y1 Z1).2.1 = (rcbJ0Dbl b X1 Y1 Z1).2.1 :=
      sub_eq_zero.mp (by rw [hY]; ring)
    have hZeq : (rcbJ0Add b X1 Y1 Z1 X1 Y1 Z1).2.2 = (rcbJ0Dbl b X1 Y1 Z1).2.2 :=
      sub_eq_zero.mp (by rw [hZ]; ring)
    exact Prod.ext hX (Prod.ext hYeq hZeq)
  · unfold rcbJ0Add
    apply Prod.ext
    · ring
    · apply Prod.ext
      · calc (Y1 * Y2 + 3 * b * (Z1 * Z2)) * (Y1 * Y2 - 3 * b * (Z1 * Z2)) +
              3 * b * ((β * X1 + Z1) * (β * X2 + Z2) - (β * X1 * (β * X2) + Z1 * Z2)) *
                (3 * (β * X1 * (β * X2)))
            = (Y1 * Y2 + 3 * b * (Z1 * Z2)) * (Y1 * Y2 - 3 * b * (Z1 * Z2)) +
              β ^ 3 * (3 * b * ((X1 + Z1) * (X2 + Z2) - (X1 * X2 + Z1 * Z2)) * (3 * (X1 * X2))) := by ring
          _ = (Y1 * Y2 + 3 * b * (Z1 * Z2)) * (Y1 * Y2 - 3 * b * (Z1 * Z2)) +
              3 * b * ((X1 + Z1) * (X2 + Z2) - (X1 * X2 + Z1 * Z2)) * (3 * (X1 * X2)) := by rw [hβ]; ring
      · calc ((Y1 + Z1) * (Y2 + Z2) - (Y1 * Y2 + Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2)) +
              ((β * X1 + Y1) * (β * X2 + Y2) - (β * X1 * (β * X2) + Y1 * Y2)) *
                (3 * (β * X1 * (β * X2)))
            = ((Y1 + Z1) * (Y2 + Z2) - (Y1 * Y2 + Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2)) +
              β ^ 3 * (((X1 + Y1) * (X2 + Y2) - (X1 * X2 + Y1 * Y2)) * (3 * (X1 * X2))) := by ring
          _ = ((Y1 + Z1) * (Y2 + Z2) - (Y1 * Y2 + Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2)) +
              ((X1 + Y1) * (X2 + Y2) - (X1 * X2 + Y1 * Y2)) * (3 * (X1 * X2)) := by rw [hβ]; ring

end B19D_1
