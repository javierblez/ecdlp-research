import Mathlib.Tactic.Ring

namespace B35D_2

abbrev Fp6 (R : Type*) := R × R × R
abbrev Fp12 (R : Type*) := Fp6 R × Fp6 R

def fp6Add {R : Type*} [CommRing R] (x y : Fp6 R) : Fp6 R :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def fp6Sub {R : Type*} [CommRing R] (x y : Fp6 R) : Fp6 R :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

def fp6Neg {R : Type*} [CommRing R] (x : Fp6 R) : Fp6 R :=
  (-x.1, -x.2.1, -x.2.2)

def fp6MulV {R : Type*} [CommRing R] (ξ : R) (x : Fp6 R) : Fp6 R :=
  (ξ * x.2.2, x.1, x.2.1)

def fp6Mul {R : Type*} [CommRing R] (ξ : R) (x y : Fp6 R) : Fp6 R :=
  (x.1 * y.1 + ξ * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + ξ * (x.2.2 * y.2.2),
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

/-- 5M Karatsuba sparse-by-dense `F_{p^6}` multiplication by `(d0, d1, 0)`. -/
def fp6Mul01 {R : Type*} [CommRing R] (ξ : R) (x : Fp6 R) (d0 d1 : R) : Fp6 R :=
  let m0 := x.1 * d0
  let m1 := x.2.1 * d1
  let m2 := (x.1 + x.2.1) * (d0 + d1) - m0 - m1
  (m0 + ξ * (x.2.2 * d1), m2, m1 + x.2.2 * d0)

def fp12Mul {R : Type*} [CommRing R] (ξ : R) (X Y : Fp12 R) : Fp12 R :=
  (fp6Add (fp6Mul ξ X.1 Y.1) (fp6MulV ξ (fp6Mul ξ X.2 Y.2)),
   fp6Add (fp6Mul ξ X.1 Y.2) (fp6Mul ξ X.2 Y.1))

def fp12Conj {R : Type*} [CommRing R] (X : Fp12 R) : Fp12 R := (X.1, fp6Neg X.2)

/-- Production `BN254` `13M` (`5M + 3M + 5M`) D-type `(0, 1, 4)` sparse-by-dense `F_{p^12}` mul. -/
def fp12MulDType13M {R : Type*} [CommRing R] (ξ : R) (X : Fp12 R) (d0 d1 d4 : R) : Fp12 R :=
  let T0 := fp6Mul01 ξ X.1 d0 d1
  let T1 : Fp6 R := (ξ * (X.2.2.2 * d4), X.2.1 * d4, X.2.2.1 * d4)
  let T2 := fp6Mul01 ξ (fp6Add X.1 X.2) d0 (d1 + d4)
  (fp6Add T0 (fp6MulV ξ T1), fp6Sub (fp6Sub T2 T0) T1)

/-- `BN254` `F_{p^12}` D-Type `(0, 1, 4)` `13M` Sparse-by-Dense Karatsuba Miller-Loop Update
    Exactness & Conjugation Equivariance Theorem over ANY `CommRing R`. -/
theorem bn254_dtype_014_sparse_by_dense_13m {R : Type*} [CommRing R]
    (ξ : R) (X : Fp12 R) (d0 d1 d4 : R) :
    (fp6Mul01 ξ X.1 d0 d1 = fp6Mul ξ X.1 (d0, d1, 0)) ∧
    (fp12MulDType13M ξ X d0 d1 d4 = fp12Mul ξ X ((d0, d1, 0), (0, d4, 0))) ∧
    (fp12Conj (fp12MulDType13M ξ X d0 d1 d4) = fp12MulDType13M ξ (fp12Conj X) d0 d1 (-d4)) := by
  rcases X with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold fp6Mul01 fp6Mul; dsimp only
    apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)]
  · unfold fp12MulDType13M fp12Mul fp6Mul01 fp6Mul fp6Add fp6Sub fp6MulV; dsimp only
    apply Prod.ext <;> (apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)])
  · unfold fp12Conj fp12MulDType13M fp6Mul01 fp6Add fp6Sub fp6Neg fp6MulV; dsimp only
    apply Prod.ext <;> (apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)])

end B35D_2
