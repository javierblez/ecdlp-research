import Mathlib.Tactic.Ring

namespace B33D_2

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  let (a0, a1, a2) := a
  let (b0, b1, b2) := b
  (a0 * b0 + xi * (a1 * b2 + a2 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b2),
   a0 * b2 + a1 * b1 + a2 * b0)

def fp12Mul {R : Type*} [CommRing R] (xi : R)
    (x y : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  let (g0, g1, g2) := fp6Mul xi x.1 y.1
  let (u0, u1, u2) := fp6Mul xi x.2 y.2
  let (v0, v1, v2) := fp6Mul xi x.1 y.2
  let (w0, w1, w2) := fp6Mul xi x.2 y.1
  ((g0 + xi * u2, g1 + u0, g2 + u1), (v0 + w0, v1 + w1, v2 + w2))

/-- `5M` Karatsuba product of dense `F_{p^6}` `(a0, a1, a2)` by sparse `(b0, b1, 0)`. -/
def fp6MulBy01 {R : Type*} [CommRing R] (xi : R) (a : R × R × R) (b0 b1 : R) : R × R × R :=
  let (a0, a1, a2) := a
  let m0 := a0 * b0
  let m1 := a1 * b1
  let m2 := (a0 + a1) * (b0 + b1) - m0 - m1
  let m3 := a2 * b0
  let m4 := a2 * b1
  (m0 + xi * m4, m2, m3 + m1)

/-- `6M` Karatsuba M-type `(0, 3, 4)` sparse-by-sparse product. -/
def mul034Sparse6M {R : Type*} [CommRing R] (xi a0 a3 a4 b0 b3 b4 : R) :
    (R × R × R) × (R × R × R) :=
  let t0 := a0 * b0
  let t3 := a3 * b3
  let t4 := a4 * b4
  let t34 := (a3 + a4) * (b3 + b4) - t3 - t4
  let s3 := (a0 + a3) * (b0 + b3) - t0 - t3
  let s4 := (a0 + a4) * (b0 + b4) - t0 - t4
  ((t0 + xi * t4, t3, t34), (s3, s4, 0))

/-- `13M` Karatsuba M-type `(0, 3, 4)` sparse-by-dense product (`3M + 5M + 5M`). -/
def mul034Dense13M {R : Type*} [CommRing R] (xi : R)
    (f : (R × R × R) × (R × R × R)) (l0 l3 l4 : R) : (R × R × R) × (R × R × R) :=
  let ((g0, g1, g2), (h0, h1, h2)) := f
  let T0 := (l0 * g0, l0 * g1, l0 * g2)
  let T1 := fp6MulBy01 xi (h0, h1, h2) l3 l4
  let T2 := fp6MulBy01 xi (g0 + h0, g1 + h1, g2 + h2) (l0 + l3) l4
  ((T0.1 + xi * T1.2.2, T0.2.1 + T1.1, T0.2.2 + T1.2.1),
   (T2.1 - T0.1 - T1.1, T2.2.1 - T0.2.1 - T1.2.1, T2.2.2 - T0.2.2 - T1.2.2))

/-- `BLS12-381` M-Type Sparse `(0, 3, 4)` `6M` Sparse-by-Sparse & `13M` Sparse-by-Dense
    Karatsuba `F_{p^{12}}` Multiplication Equivalence Theorem over ANY `CommRing R`. -/
theorem mtype_034_sparse_6m_and_13m_mul {R : Type*} [CommRing R]
    (xi a0 a3 a4 b0 b3 b4 g0 g1 g2 h0 h1 h2 l0 l3 l4 : R) :
    (mul034Sparse6M xi a0 a3 a4 b0 b3 b4 =
      fp12Mul xi ((a0, 0, 0), (a3, a4, 0)) ((b0, 0, 0), (b3, b4, 0))) ∧
    (mul034Dense13M xi ((g0, g1, g2), (h0, h1, h2)) l0 l3 l4 =
      fp12Mul xi ((g0, g1, g2), (h0, h1, h2)) ((l0, 0, 0), (l3, l4, 0))) := by
  constructor
  · unfold mul034Sparse6M fp12Mul fp6Mul; dsimp only
    refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
                    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · unfold mul034Dense13M fp6MulBy01 fp12Mul fp6Mul; dsimp only
    refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
                    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

end B33D_2
