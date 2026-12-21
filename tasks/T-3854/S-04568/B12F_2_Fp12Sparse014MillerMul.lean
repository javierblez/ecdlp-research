import Mathlib.Tactic.Ring

namespace B12F_2

/-- Cubic layer `R[v]/(v^3 - ξ)` multiplication and `v`-shift. -/
def cMul {R : Type*} [CommRing R] (xi : R) (x y : R × R × R) : R × R × R :=
  (x.1 * y.1 + xi * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + xi * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

def cAdd {R : Type*} [CommRing R] (x y : R × R × R) : R × R × R :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def cMulV {R : Type*} [CommRing R] (xi : R) (x : R × R × R) : R × R × R :=
  (xi * x.2.2, x.1, x.2.1)

/-- Full `F_{p^12} = F_{p^6}[w]/(w^2 - v)` multiplication over any `CommRing R`. -/
def fp12Mul {R : Type*} [CommRing R] (xi : R)
    (a b : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  (cAdd (cMul xi a.1 b.1) (cMulV xi (cMul xi a.2 b.2)),
   cAdd (cMul xi a.1 b.2) (cMul xi a.2 b.1))

/-- Exact 6-multiplication Karatsuba formula for multiplying two D-type sparse `(0, 1, 4)`
    Miller lines `((l0, l1, 0), (0, l4, 0))` and `((m0, m1, 0), (0, m4, 0))` in `F_{p^12}`
    (reducing 18 `F_{p^2}` multiplications to 6). -/
theorem fp12_sparse_014_karatsuba_6M {R : Type*} [CommRing R] (xi l0 l1 l4 m0 m1 m4 : R) :
    let t0 := l0 * m0
    let t1 := l1 * m1
    let t4 := l4 * m4
    let k01 := (l0 + l1) * (m0 + m1) - t0 - t1
    let k04 := (l0 + l4) * (m0 + m4) - t0 - t4
    let k14 := (l1 + l4) * (m1 + m4) - t1 - t4
    ((t0 + xi * t4, k01, t1), (0, k04, k14)) =
      fp12Mul xi ((l0, l1, 0), (0, l4, 0)) ((m0, m1, 0), (0, m4, 0)) := by
  unfold fp12Mul cAdd cMul cMulV
  dsimp only
  refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

end B12F_2
