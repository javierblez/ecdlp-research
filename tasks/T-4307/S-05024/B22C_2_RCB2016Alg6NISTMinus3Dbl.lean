import Mathlib.Tactic.Ring

namespace B22C_2

def nistProjRes {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  Y ^ 2 * Z - (X ^ 3 - 3 * X * Z ^ 2 + b * Z ^ 3)

/-- Renes-Costello-Batina (Eurocrypt 2016) Algorithm 6 dedicated `a = -3` (NIST P-256/P-384/P-521)
    factored-3 exception-free complete projective doubling over ANY `CommRing R`. -/
def rcbAlg6 {R : Type*} [CommRing R] (b X Y Z : R) : R × R × R :=
  let t0 := X ^ 2; let t1 := Y ^ 2; let t2 := Z ^ 2
  let t3 := 2 * X * Y; let t4 := 2 * X * Z; let t5 := 2 * Y * Z
  let U := 3 * (b * t2 - t4)
  let V := 3 * (b * t4 - t0 - 3 * t2)
  let W := 3 * (t0 - t2)
  (t3 * (t1 - U) - t5 * V,
   W * V + (t1 + U) * (t1 - U),
   4 * t5 * t1)

/-- RCB (2016) Algorithm 6 (`a = -3`, NIST curves) Complete Projective Doubling Theorem over ANY
    `CommRing R`: full curve closure `E(rcbAlg6 P) = 8*Y^3*Q6*E(P)`, infinity preservation,
    2-torsion annihilation, and negation equivariance. -/
theorem rcb_alg6_nist_minus3_complete_dbl {R : Type*} [CommRing R] (b X Y Z : R)
    (hpt : nistProjRes b X Y Z = 0) :
    let P3 := rcbAlg6 b X Y Z
    (nistProjRes b P3.1 P3.2.1 P3.2.2 = 0) ∧
    (rcbAlg6 b 0 1 0 = (0, 1, 0)) ∧
    ((rcbAlg6 b X 0 Z).1 = 0 ∧ (rcbAlg6 b X 0 Z).2.2 = 0) ∧
    (rcbAlg6 b X (-Y) Z = (-P3.1, P3.2.1, -P3.2.2)) := by
  dsimp only
  let Q6 : R :=
    Y ^ 6 - 63 * b * Y ^ 4 * Z ^ 2 - 81 * b ^ 2 * Y ^ 2 * Z ^ 4 - 324 * b ^ 2 * X ^ 3 * Z ^ 3 -
    81 * b ^ 3 * Z ^ 6 + 45 * X * Y ^ 4 * Z - 162 * b * X * Y ^ 2 * Z ^ 3 +
    324 * b * X ^ 4 * Z ^ 2 + 81 * b ^ 2 * X * Z ^ 5 + 162 * X ^ 2 * Y ^ 2 * Z ^ 2 -
    81 * X ^ 5 * Z + 1134 * b * X ^ 2 * Z ^ 4 + 486 * Y ^ 2 * Z ^ 4 -
    486 * X ^ 3 * Z ^ 3 + 486 * b * Z ^ 6 - 1701 * X * Z ^ 5
  have hid :
      nistProjRes b (rcbAlg6 b X Y Z).1 (rcbAlg6 b X Y Z).2.1 (rcbAlg6 b X Y Z).2.2 =
      8 * Y ^ 3 * Q6 * nistProjRes b X Y Z := by
    unfold nistProjRes rcbAlg6
    dsimp only [Q6]
    ring
  refine ⟨by rw [hid, hpt]; ring, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold rcbAlg6; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbAlg6; dsimp only; ring
  · unfold rcbAlg6; dsimp only; ring
  · unfold rcbAlg6; apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B22C_2
