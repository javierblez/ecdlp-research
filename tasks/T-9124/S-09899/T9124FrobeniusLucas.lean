import Mathlib.Tactic

/-!
# T-9124 (`ECDLP.R390.H1`): Frobenius Lucas recurrences and extension-field
order factorizations

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R390

/-- Second Frobenius trace `t_2 = t^2 - 2p`. -/
def t2 {R : Type*} [CommRing R] (p t : R) : R := t ^ 2 - 2 * p

/-- Third Frobenius trace `t_3 = t^3 - 3pt`. -/
def t3 {R : Type*} [CommRing R] (p t : R) : R := t ^ 3 - 3 * p * t

/-- Fourth Frobenius trace `t_4 = t^4 - 4pt^2 + 2p^2`. -/
def t4 {R : Type*} [CommRing R] (p t : R) : R :=
  t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2

/-- Extension-field curve order `N_1(p,t) = p + 1 - t`. -/
def N1 {R : Type*} [CommRing R] (p t : R) : R := p + 1 - t

/-- Extension-field curve order `N_2(p,t) = p^2 + 1 - t_2`. -/
def N2 {R : Type*} [CommRing R] (p t : R) : R := p ^ 2 + 1 - t2 p t

/-- Extension-field curve order `N_3(p,t) = p^3 + 1 - t_3`. -/
def N3 {R : Type*} [CommRing R] (p t : R) : R := p ^ 3 + 1 - t3 p t

/-- Extension-field curve order `N_4(p,t) = p^4 + 1 - t_4`. -/
def N4 {R : Type*} [CommRing R] (p t : R) : R := p ^ 4 + 1 - t4 p t

/-- **`ECDLP.R390.H1`**: Lucas recurrences for `t_2,t_3,t_4`, the
quadratic-twist factorization `N_2 = N_1(p,t) N_1(p,-t)`, the cubic
cofactor `N_3 = N_1(p,t)*(p^2-p+1+(p+1)t+t^2)`, and the quartic
factorization `N_4 = N_2(p,t)*(p^2+1+t_2)`. -/
theorem H1 {R : Type*} [CommRing R] (p t : R) :
    t2 p t = t * t - 2 * p ∧
    t3 p t = t * t2 p t - p * t ∧
    t4 p t = t * t3 p t - p * t2 p t ∧
    N2 p t = N1 p t * N1 p (-t) ∧
    N3 p t = N1 p t * (p ^ 2 - p + 1 + (p + 1) * t + t ^ 2) ∧
    N4 p t = N2 p t * (p ^ 2 + 1 + t2 p t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t2; ring
  · unfold t3 t2; ring
  · unfold t4 t3 t2; ring
  · unfold N2 N1 t2; ring
  · unfold N3 N1 t3; ring
  · unfold N4 N2 t4 t2; ring

end ECDLP.R390
