import Mathlib.Tactic.Ring

namespace B18D_1

def j0ProjRes {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  Y ^ 2 * Z - (X ^ 3 + b * Z ^ 3)

/-- Renes-Costello-Batina (Eurocrypt 2016) Algorithm 9 exception-free complete projective doubling
    for `j = 0` (`a = 0`) curves `Y^2*Z = X^3 + b*Z^3` (used in BLS12-381, BN254, secp256k1). -/
def rcbJ0Dbl {R : Type*} [CommRing R] (b X Y Z : R) : R × R × R :=
  let t0 := Y * Y
  let Z3a := 8 * t0
  let t1 := Y * Z
  let t2 := 3 * b * Z * Z
  let X3a := t2 * Z3a
  let Y3a := t0 + t2
  let Z3 := t1 * Z3a
  let t2b := t0 - 3 * t2
  let Y3 := t2b * Y3a + X3a
  let X3 := 2 * X * Y * t2b
  (X3, Y3, Z3)

/-- Exact ideal closure, exception-free infinity & 2-torsion behavior, and exact CM `φ`-equivariance
    of Renes-Costello-Batina Algorithm 9 over ANY `CommRing R`. -/
theorem rcb_j0_alg9_laws {R : Type*} [CommRing R] (b β X Y Z : R)
    (hpt : j0ProjRes b X Y Z = 0) :
    let P3 := rcbJ0Dbl b X Y Z
    (j0ProjRes b P3.1 P3.2.1 P3.2.2 = 0) ∧
    (rcbJ0Dbl b 0 1 0 = (0, 1, 0)) ∧
    (rcbJ0Dbl b X 0 Z = (0, -27 * b ^ 2 * Z ^ 4, 0)) ∧
    (rcbJ0Dbl b (β * X) Y Z = (β * P3.1, P3.2.1, P3.2.2)) := by
  dsimp only
  have hid :
      j0ProjRes b (rcbJ0Dbl b X Y Z).1 (rcbJ0Dbl b X Y Z).2.1 (rcbJ0Dbl b X Y Z).2.2 =
      8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * j0ProjRes b X Y Z := by
    unfold j0ProjRes rcbJ0Dbl; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hid, hpt]; ring
  · unfold rcbJ0Dbl
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbJ0Dbl
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbJ0Dbl
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B18D_1
