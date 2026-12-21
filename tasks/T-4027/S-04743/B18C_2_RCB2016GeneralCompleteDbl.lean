import Mathlib.Tactic.Ring

namespace B18C_2

def projRes {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  Y ^ 2 * Z - (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)

/-- Renes-Costello-Batina (Eurocrypt 2016) Algorithm 3 exception-free complete projective doubling
    for arbitrary short-Weierstrass curves `Y^2*Z = X^3 + a*X*Z^2 + b*Z^3`. -/
def rcbDbl {R : Type*} [CommRing R] (a b X Y Z : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X * X
  let t1 := Y * Y
  let t2 := Z * Z
  let t3 := 2 * X * Y
  let Z3a := 2 * X * Z
  let X3a := a * Z3a
  let Y3a := b3 * t2 + X3a
  let X3b := t1 - Y3a
  let Y3b := t1 + Y3a
  let Y3c := X3b * Y3b
  let X3c := t3 * X3b
  let Z3b := b3 * Z3a
  let t2a := a * t2
  let t3a := a * (t0 - t2a) + Z3b
  let Y3 := Y3c + (3 * t0 + t2a) * t3a
  let t0a := 2 * Y * Z
  let X3 := X3c - t0a * t3a
  let Z3 := 4 * t0a * t1
  (X3, Y3, Z3)

/-- Exact polynomial ideal closure, exception-free point-at-infinity preservation, and 2-torsion
    annihilation of Renes-Costello-Batina (Eurocrypt 2016) Algorithm 3 over ANY `CommRing R`. -/
theorem rcb_general_complete_dbl_laws {R : Type*} [CommRing R] (a b X Y Z : R)
    (hpt : projRes a b X Y Z = 0) :
    let P3 := rcbDbl a b X Y Z
    (projRes a b P3.1 P3.2.1 P3.2.2 = 0) ∧
    (rcbDbl a b 0 1 0 = (0, 1, 0)) ∧
    ((rcbDbl a b X 0 Z).1 = 0 ∧ (rcbDbl a b X 0 Z).2.2 = 0) ∧
    (rcbDbl a b X (-Y) Z = (-P3.1, P3.2.1, -P3.2.2)) := by
  dsimp only
  let Q2 : R :=
    Y ^ 6 - 63 * b * Y ^ 4 * Z ^ 2 - 81 * b ^ 2 * Y ^ 2 * Z ^ 4 - 324 * b ^ 2 * X ^ 3 * Z ^ 3 -
    81 * b ^ 3 * Z ^ 6 - 15 * a * X * Y ^ 4 * Z + 54 * a * b * X * Y ^ 2 * Z ^ 3 -
    108 * a * b * X ^ 4 * Z ^ 2 - 27 * a * b ^ 2 * X * Z ^ 5 + 18 * a ^ 2 * X ^ 2 * Y ^ 2 * Z ^ 2 -
    9 * a ^ 2 * X ^ 5 * Z + 126 * a ^ 2 * b * X ^ 2 * Z ^ 4 - 18 * a ^ 3 * Y ^ 2 * Z ^ 4 +
    18 * a ^ 3 * X ^ 3 * Z ^ 3 - 18 * a ^ 3 * b * Z ^ 6 - 21 * a ^ 4 * X * Z ^ 5
  have hid :
      projRes a b (rcbDbl a b X Y Z).1 (rcbDbl a b X Y Z).2.1 (rcbDbl a b X Y Z).2.2 =
      8 * Y ^ 3 * Q2 * projRes a b X Y Z := by
    unfold projRes rcbDbl
    dsimp only [Q2]
    ring
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hid, hpt]; ring
  · unfold rcbDbl
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbDbl; dsimp only; ring
  · unfold rcbDbl; dsimp only; ring
  · unfold rcbDbl
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B18C_2
