import Mathlib.Tactic.Ring

namespace B14D_2

def cAdd {R : Type*} [CommRing R] (x y : R × R × R) : R × R × R :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def cSub {R : Type*} [CommRing R] (x y : R × R × R) : R × R × R :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

def cMul {R : Type*} [CommRing R] (xi : R) (x y : R × R × R) : R × R × R :=
  (x.1 * y.1 + xi * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + xi * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

def cMulV {R : Type*} [CommRing R] (xi : R) (x : R × R × R) : R × R × R :=
  (xi * x.2.2, x.1, x.2.1)

def fp12Mul {R : Type*} [CommRing R] (xi : R)
    (a b : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  (cAdd (cMul xi a.1 b.1) (cMulV xi (cMul xi a.2 b.2)),
   cAdd (cMul xi a.1 b.2) (cMul xi a.2 b.1))

/-- 5-multiplication sparse `F_{p^6}` product `(f0, f1, f2) * (c0, c1, 0)`. -/
def sp5 {R : Type*} [CommRing R] (xi f0 f1 f2 c0 c1 : R) : R × R × R :=
  let t0 := f0 * c0
  let t1 := f1 * c1
  let m01 := (f0 + f1) * (c0 + c1)
  (t0 + xi * (f2 * c1), m01 - t0 - t1, t1 + f2 * c0)

/-- 3-multiplication monomial product `(f0, f1, f2) * (0, c1, 0)`. -/
def sp3 {R : Type*} [CommRing R] (xi f0 f1 f2 c1 : R) : R × R × R :=
  (xi * (f2 * c1), f0 * c1, f1 * c1)

/-- Production 13-multiplication Karatsuba dense-by-sparse `(0, 1, 4)` Miller-loop update in `F_{p^12}`:
    `T0 = sp5(a, l0, l1)` (5M), `T1 = sp3(b, l4)` (3M), `T2 = sp5(a + b, l0, l1 + l4)` (5M),
    total = 13 `F_{p^2}` multiplications matching exact full `fp12Mul` over ANY `CommRing R`. -/
theorem fp12_dense_by_sparse_014_13M {R : Type*} [CommRing R]
    (xi a0 a1 a2 b0 b1 b2 l0 l1 l4 : R) :
    let T0 := sp5 xi a0 a1 a2 l0 l1
    let T1 := sp3 xi b0 b1 b2 l4
    let T2 := sp5 xi (a0 + b0) (a1 + b1) (a2 + b2) l0 (l1 + l4)
    (cAdd T0 (cMulV xi T1), cSub (cSub T2 T0) T1) =
      fp12Mul xi ((a0, a1, a2), (b0, b1, b2)) ((l0, l1, 0), (0, l4, 0)) := by
  unfold sp5 sp3 fp12Mul cAdd cSub cMul cMulV
  dsimp only
  refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

end B14D_2
