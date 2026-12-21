import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B27C_2

abbrev Tower6 (R : Type*) := R × R × R × R × R × R

def t6Mul {R : Type*} [CommRing R] (xi : R) (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 * b0 + xi * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + xi * (a3 * b5 + a4 * b4 + a5 * b3),
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + xi * (a4 * b5 + a5 * b4),
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + xi * (a5 * b5),
   a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)

/-- `6M` Karatsuba product of two D-type `(0, 1, 4)` sparse Miller lines `(a0, a1, 0, 0, a4, 0)`. -/
def mul014Karatsuba {R : Type*} [CommRing R] (xi a0 a1 a4 b0 b1 b4 : R) : Tower6 R :=
  let t0 := a0 * b0
  let t1 := a1 * b1
  let t4 := a4 * b4
  let t01 := (a0 + a1) * (b0 + b1)
  let t04 := (a0 + a4) * (b0 + b4)
  let t14 := (a1 + a4) * (b1 + b4)
  (t0, t01 - t0 - t1, t1 + xi * t4, 0, t04 - t0 - t4, t14 - t1 - t4)

def fp6Add {R : Type*} [CommRing R] (a b : R × R × R) : R × R × R :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def fp6Sub {R : Type*} [CommRing R] (a b : R × R × R) : R × R × R :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def fp6MulV {R : Type*} [CommRing R] (xi : R) (a : R × R × R) : R × R × R :=
  (xi * a.2.2, a.1, a.2.1)

def fp6Mul {R : Type*} [CommRing R] (xi : R) (a b : R × R × R) : R × R × R :=
  (a.1 * b.1 + xi * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + xi * (a.2.2 * b.2.2),
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

def fp12Mul {R : Type*} [CommRing R] (xi : R)
    (a b : (R × R × R) × (R × R × R)) : (R × R × R) × (R × R × R) :=
  (fp6Add (fp6Mul xi a.1 b.1) (fp6MulV xi (fp6Mul xi a.2 b.2)),
   fp6Add (fp6Mul xi a.1 b.2) (fp6Mul xi a.2 b.1))

def relNorm12 {R : Type*} [CommRing R] (xi : R)
    (a : (R × R × R) × (R × R × R)) : R × R × R :=
  fp6Sub (fp6Mul xi a.1 a.1) (fp6MulV xi (fp6Mul xi a.2 a.2))

/-- D-Type `(0, 1, 4)` `6M` Karatsuba Sparse Miller-Line Product & Exact `F_{p^12}/F_{p^6}`
    Relative Norm Multiplicativity Theorem over ANY `CommRing R`. -/
theorem dtype_014_6m_and_rel_norm12_mul {R : Type*} [CommRing R] (xi a0 a1 a4 b0 b1 b4 : R)
    (x y : (R × R × R) × (R × R × R)) :
    (mul014Karatsuba xi a0 a1 a4 b0 b1 b4 = t6Mul xi (a0, a1, 0, 0, a4, 0) (b0, b1, 0, 0, b4, 0)) ∧
    (relNorm12 xi (fp12Mul xi x y) = fp6Mul xi (relNorm12 xi x) (relNorm12 xi y)) := by
  constructor
  · unfold mul014Karatsuba t6Mul; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  · rcases x with ⟨⟨x0, x1, x2⟩, ⟨x3, x4, x5⟩⟩
    rcases y with ⟨⟨y0, y1, y2⟩, ⟨y3, y4, y5⟩⟩
    unfold relNorm12 fp12Mul fp6Add fp6Sub fp6MulV fp6Mul; dsimp only
    apply Prod.ext; · ring
    apply Prod.ext <;> ring

end B27C_2
