import Mathlib.Tactic.Ring

namespace B20D_1

def j0ProjRes {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  Y ^ 2 * Z - (X ^ 3 + b * Z ^ 3)

/-- Renes-Costello-Batina (Eurocrypt 2016) Algorithm 8 exception-free mixed complete addition
    (`a = 0`, `Z2 = 1`, 11M) on `Y^2*Z = X^3 + b*Z^3` (used in BLS12-381, BN254, secp256k1). -/
def rcbJ0Madd {R : Type*} [CommRing R] (b X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * x2
  let t1 := Y1 * y2
  let t3 := (X1 + Y1) * (x2 + y2) - (t0 + t1)
  let t4 := y2 * Z1 + Y1
  let t5 := x2 * Z1 + X1
  let A := 3 * t0
  let B := b3 * Z1
  let C := t1 - B
  let D := t1 + B
  let E := b3 * t5
  (t3 * C - t4 * E, D * C + E * A, t4 * D + t3 * A)

/-- Exception-free identity, inverse, doubling-at-affine, and CM `φ`-equivariance of RCB Algorithm 8
    mixed addition (`Z2 = 1`) plus full curve preservation over ANY `CommRing R`. -/
theorem rcb_j0_alg8_mixed_add_laws {R : Type*} [CommRing R]
    (b β X1 Y1 Z1 x2 y2 : R)
    (h1 : j0ProjRes b X1 Y1 Z1 = 0) (h2 : y2 ^ 2 - (x2 ^ 3 + b) = 0) (hβ : β ^ 3 = 1) :
    let P3 := rcbJ0Madd b X1 Y1 Z1 x2 y2
    (rcbJ0Madd b 0 1 0 x2 y2 = (y2 * x2, y2 * y2, y2)) ∧
    ((rcbJ0Madd b x2 (-y2) 1 x2 y2).1 = 0 ∧ (rcbJ0Madd b x2 (-y2) 1 x2 y2).2.2 = 0) ∧
    (rcbJ0Madd b (β * X1) Y1 Z1 (β * x2) y2 = (β * P3.1, P3.2.1, P3.2.2)) ∧
    (j0ProjRes b P3.1 P3.2.1 P3.2.2 = 0) := by
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold rcbJ0Madd; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbJ0Madd; dsimp only; ring
  · unfold rcbJ0Madd; dsimp only; ring
  · unfold rcbJ0Madd
    apply Prod.ext; · ring
    apply Prod.ext
    · calc (Y1 * y2 + 3 * b * Z1) * (Y1 * y2 - 3 * b * Z1) +
            3 * b * (β * x2 * Z1 + β * X1) * (3 * (β * X1 * (β * x2)))
          = (Y1 * y2 + 3 * b * Z1) * (Y1 * y2 - 3 * b * Z1) +
            β ^ 3 * (3 * b * (x2 * Z1 + X1) * (3 * (X1 * x2))) := by ring
        _ = (Y1 * y2 + 3 * b * Z1) * (Y1 * y2 - 3 * b * Z1) +
            3 * b * (x2 * Z1 + X1) * (3 * (X1 * x2)) := by rw [hβ]; ring
    · calc (y2 * Z1 + Y1) * (Y1 * y2 + 3 * b * Z1) +
            ((β * X1 + Y1) * (β * x2 + y2) - (β * X1 * (β * x2) + Y1 * y2)) *
              (3 * (β * X1 * (β * x2)))
          = (y2 * Z1 + Y1) * (Y1 * y2 + 3 * b * Z1) +
            β ^ 3 * (((X1 + Y1) * (x2 + y2) - (X1 * x2 + Y1 * y2)) * (3 * (X1 * x2))) := by ring
        _ = (y2 * Z1 + Y1) * (Y1 * y2 + 3 * b * Z1) +
            ((X1 + Y1) * (x2 + y2) - (X1 * x2 + Y1 * y2)) * (3 * (X1 * x2)) := by rw [hβ]; ring
  · -- Full curve closure (specialization of Algorithm 7 ideal identity at `Z2 = 1`)!
    let Q1 : R :=
      (-1) * Y1 ^ 3 * y2 ^ 6 + 18 * b * Y1 ^ 2 * Z1 * y2 ^ 5 - 27 * b * Y1 ^ 2 * Z1 * x2 ^ 3 * y2 ^ 3 +
      9 * b * Y1 ^ 3 * y2 ^ 4 - 27 * b * Y1 ^ 3 * x2 ^ 6 - 27 * b * X1 * Y1 * Z1 * x2 ^ 2 * y2 ^ 4 +
      27 * b * X1 * Y1 ^ 2 * x2 ^ 2 * y2 ^ 3 - 81 * b * X1 * Y1 ^ 2 * x2 ^ 5 * y2 -
      81 * b * X1 ^ 2 * Y1 * x2 ^ 4 * y2 ^ 2 - 27 * b * X1 ^ 3 * x2 ^ 3 * y2 ^ 3 +
      27 * b ^ 2 * Z1 ^ 3 * x2 ^ 3 * y2 ^ 3 - 108 * b ^ 2 * Y1 * Z1 ^ 2 * y2 ^ 4 +
      243 * b ^ 2 * Y1 * Z1 ^ 2 * x2 ^ 6 - 108 * b ^ 2 * Y1 ^ 2 * Z1 * y2 ^ 3 +
      243 * b ^ 2 * Y1 ^ 2 * Z1 * x2 ^ 3 * y2 - 27 * b ^ 2 * Y1 ^ 3 * y2 ^ 2 -
      81 * b ^ 2 * X1 * Z1 ^ 2 * x2 ^ 2 * y2 ^ 3 + 243 * b ^ 2 * X1 * Z1 ^ 2 * x2 ^ 5 * y2 +
      486 * b ^ 2 * X1 * Y1 * Z1 * x2 ^ 5 + 81 * b ^ 2 * X1 * Y1 ^ 2 * x2 ^ 2 * y2 +
      486 * b ^ 2 * X1 ^ 2 * Z1 * x2 ^ 4 * y2 + 243 * b ^ 2 * X1 ^ 2 * Y1 * x2 ^ 4 +
      243 * b ^ 2 * X1 ^ 3 * x2 ^ 3 * y2 + 216 * b ^ 3 * Z1 ^ 3 * y2 ^ 3 -
      243 * b ^ 3 * Z1 ^ 3 * x2 ^ 3 * y2 + 324 * b ^ 3 * Y1 * Z1 ^ 2 * y2 ^ 2 +
      162 * b ^ 3 * Y1 ^ 2 * Z1 * y2 + 27 * b ^ 3 * Y1 ^ 3 -
      243 * b ^ 3 * X1 * Z1 ^ 2 * x2 ^ 2 * y2 + 243 * b ^ 3 * X1 * Y1 * Z1 * x2 ^ 2
    let Q2 : R :=
      (-1) * Y1 ^ 6 * y2 ^ 3 - 18 * b * Y1 ^ 4 * Z1 ^ 2 * y2 ^ 3 - 9 * b * Y1 ^ 5 * Z1 * y2 ^ 2 -
      27 * b * Y1 ^ 5 * Z1 * x2 ^ 3 - 81 * b * X1 * Y1 ^ 4 * Z1 * x2 ^ 2 * y2 -
      54 * b * X1 ^ 2 * Y1 ^ 3 * Z1 * x2 * y2 ^ 2 - 27 * b * X1 ^ 2 * Y1 ^ 4 * x2 * y2 +
      27 * b ^ 2 * Y1 ^ 2 * Z1 ^ 4 * y2 ^ 3 + 162 * b ^ 2 * Y1 ^ 3 * Z1 ^ 3 * y2 ^ 2 +
      270 * b ^ 2 * Y1 ^ 3 * Z1 ^ 3 * x2 ^ 3 + 135 * b ^ 2 * Y1 ^ 4 * Z1 ^ 2 * y2 +
      27 * b ^ 2 * Y1 ^ 5 * Z1 + 324 * b ^ 2 * X1 * Y1 ^ 2 * Z1 ^ 3 * x2 ^ 2 * y2 +
      486 * b ^ 2 * X1 * Y1 ^ 3 * Z1 ^ 2 * x2 ^ 2 + 162 * b ^ 2 * X1 ^ 2 * Y1 * Z1 ^ 3 * x2 * y2 ^ 2 +
      486 * b ^ 2 * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 2 * x2 * y2 + 162 * b ^ 2 * X1 ^ 2 * Y1 ^ 3 * Z1 * x2 -
      81 * b ^ 3 * Y1 * Z1 ^ 5 * y2 ^ 2 - 243 * b ^ 3 * Y1 * Z1 ^ 5 * x2 ^ 3 -
      162 * b ^ 3 * Y1 ^ 2 * Z1 ^ 4 * y2 - 54 * b ^ 3 * Y1 ^ 3 * Z1 ^ 3 -
      243 * b ^ 3 * X1 * Z1 ^ 5 * x2 ^ 2 * y2 - 486 * b ^ 3 * X1 * Y1 * Z1 ^ 4 * x2 ^ 2 -
      243 * b ^ 3 * X1 ^ 2 * Z1 ^ 4 * x2 * y2 - 486 * b ^ 3 * X1 ^ 2 * Y1 * Z1 ^ 3 * x2 +
      243 * b ^ 4 * Z1 ^ 6 * y2 + 243 * b ^ 4 * Y1 * Z1 ^ 5
    have hid :
        j0ProjRes b (rcbJ0Madd b X1 Y1 Z1 x2 y2).1 (rcbJ0Madd b X1 Y1 Z1 x2 y2).2.1
          (rcbJ0Madd b X1 Y1 Z1 x2 y2).2.2 =
        (-Q1) * j0ProjRes b X1 Y1 Z1 + (-Q2) * (y2 ^ 2 - (x2 ^ 3 + b)) := by
      unfold j0ProjRes rcbJ0Madd
      dsimp only [Q1, Q2]
      ring
    rw [hid, h1, h2]; ring

end B20D_1
