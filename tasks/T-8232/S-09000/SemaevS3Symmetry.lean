import Mathlib.Tactic

/-!
# T-8232 companion: Semaev's 3rd summation polynomial and full S_3 symmetry

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R360`
proving `ECDLP.R360.H1`: Semaev's general 3rd summation polynomial
`f_3(x1,x2,x3)` equals the elementary-symmetric expression
`(e2 - a)^2 - 4*e1*(e3 + b)` over any commutative ring and is invariant under
the S_3 generators `(x1,x2,x3) -> (x2,x1,x3)` and `(x1,x2,x3) -> (x1,x3,x2)`.
-/

namespace ECDLP.R360

/-- Semaev's general 3rd summation polynomial for `E_{a,b}: y^2 = x^3 + a*x + b`. -/
def semaev3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

/-- First elementary symmetric polynomial `e1 = x1 + x2 + x3`. -/
def e1 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R := x1 + x2 + x3

/-- Second elementary symmetric polynomial `e2 = x1*x2 + x1*x3 + x2*x3`. -/
def e2 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 * x2 + x1 * x3 + x2 * x3

/-- Third elementary symmetric polynomial `e3 = x1*x2*x3`. -/
def e3 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R := x1 * x2 * x3

/-- **T-8232 target theorem `ECDLP.R360.H1`**: exact symmetric form and
S_3-generator invariance of `semaev3`. -/
theorem H1 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    semaev3 a b x1 x2 x3 =
      (e2 x1 x2 x3 - a) ^ 2 - 4 * e1 x1 x2 x3 * (e3 x1 x2 x3 + b) ∧
    semaev3 a b x2 x1 x3 = semaev3 a b x1 x2 x3 ∧
    semaev3 a b x1 x3 x2 = semaev3 a b x1 x2 x3 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [semaev3, e1, e2, e3]
    ring
  · dsimp only [semaev3]
    ring
  · dsimp only [semaev3]
    ring

/-- Additional transposition generator `(x1,x2,x3) -> (x3,x2,x1)` invariance. -/
theorem semaev3_swap13 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    semaev3 a b x3 x2 x1 = semaev3 a b x1 x2 x3 := by
  dsimp only [semaev3]
  ring

/-- Full cyclic invariance `(x1,x2,x3) -> (x2,x3,x1)`. -/
theorem semaev3_cyclic {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    semaev3 a b x2 x3 x1 = semaev3 a b x1 x2 x3 := by
  dsimp only [semaev3]
  ring

end ECDLP.R360
