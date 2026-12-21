import Mathlib.Tactic.Ring

namespace B16D_2

abbrev Fp6 (R : Type*) := R × R × R
abbrev Fp12 (R : Type*) := Fp6 R × Fp6 R

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : Fp6 R) : Fp6 R :=
  (a.1 * b.1 + xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + xi * a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

def fp12Mul {R : Type*} [CommRing R] (xi : R) (A B : Fp12 R) : Fp12 R :=
  let ac := fp6Mul xi A.1 B.1
  let bd := fp6Mul xi A.2 B.2
  let ad := fp6Mul xi A.1 B.2
  let bc := fp6Mul xi A.2 B.1
  ((ac.1 + xi * bd.2.2, ac.2.1 + bd.1, ac.2.2 + bd.2.1),
   (ad.1 + bc.1, ad.2.1 + bc.2.1, ad.2.2 + bc.2.2))

/-- 6-multiplication Karatsuba sparse-by-sparse `M`-type `(034) * (034)` product (BLS12-381). -/
def m034SparseSparse6M {R : Type*} [CommRing R] (xi d0 d3 d4 e0 e3 e4 : R) : Fp12 R :=
  let t0 := d0 * e0
  let t3 := d3 * e3
  let t4 := d4 * e4
  let t34 := (d3 + d4) * (e3 + e4) - t3 - t4
  let t03 := (d0 + d3) * (e0 + e3) - t0 - t3
  let t04 := (d0 + d4) * (e0 + e4) - t0 - t4
  ((t0 + xi * t4, t3, t34), (t03, t04, 0))

/-- 13-multiplication Karatsuba dense-by-sparse `dense * (034)` Miller update (3M + 5M + 5M). -/
def m034DenseSparse13M {R : Type*} [CommRing R] (xi : R) (A : Fp12 R) (d0 d3 d4 : R) : Fp12 R :=
  let ((a0, a1, a2), (b0, b1, b2)) := A
  let t0_0 := a0 * d0; let t0_1 := a1 * d0; let t0_2 := a2 * d0
  let p0 := b0 * d3; let p1 := b1 * d4
  let p2 := (b0 + b1) * (d3 + d4) - p0 - p1
  let p3 := b2 * d3; let p4 := b2 * d4
  let t1_0 := p0 + xi * p4; let t1_1 := p2; let t1_2 := p1 + p3
  let s0 := a0 + b0; let s1 := a1 + b1; let s2 := a2 + b2
  let r0 := d0 + d3
  let q0 := s0 * r0; let q1 := s1 * d4
  let q2 := (s0 + s1) * (r0 + d4) - q0 - q1
  let q3 := s2 * r0; let q4 := s2 * d4
  let t2_0 := q0 + xi * q4; let t2_1 := q2; let t2_2 := q1 + q3
  ((t0_0 + xi * t1_2, t0_1 + t1_0, t0_2 + t1_1),
   (t2_0 - t0_0 - t1_0, t2_1 - t0_1 - t1_1, t2_2 - t0_2 - t1_2))

/-- Exact equivalence of BOTH production `BLS12-381` M-type `(034)` Karatsuba formulas (6M sparse-by-sparse
    and 13M dense-by-sparse) with full `F_{p^{12}}` tower multiplication over ANY `CommRing R`. -/
theorem m034_6m_and_13m_exact {R : Type*} [CommRing R]
    (xi a0 a1 a2 b0 b1 b2 d0 d3 d4 e0 e3 e4 : R) :
    (m034SparseSparse6M xi d0 d3 d4 e0 e3 e4 =
      fp12Mul xi ((d0, 0, 0), (d3, d4, 0)) ((e0, 0, 0), (e3, e4, 0))) ∧
    (m034DenseSparse13M xi ((a0, a1, a2), (b0, b1, b2)) d0 d3 d4 =
      fp12Mul xi ((a0, a1, a2), (b0, b1, b2)) ((d0, 0, 0), (d3, d4, 0))) := by
  unfold m034SparseSparse6M m034DenseSparse13M fp12Mul fp6Mul
  constructor
  · apply Prod.ext
    · apply Prod.ext; · ring
      apply Prod.ext <;> ring
    · apply Prod.ext; · ring
      apply Prod.ext <;> ring
  · apply Prod.ext
    · apply Prod.ext; · ring
      apply Prod.ext <;> ring
    · apply Prod.ext; · ring
      apply Prod.ext <;> ring

end B16D_2
