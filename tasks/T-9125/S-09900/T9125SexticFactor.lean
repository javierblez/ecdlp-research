import Mathlib.Tactic

/-!
# T-9125 (`ECDLP.R390.H2`): complete sextic factorization
`N_6(p,t) = N_3(p,t) N_3(p,-t) = N_2(p,t) C_3(p,t) C_3(p,-t)`

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R390

/-- Second Frobenius trace `t_2 = t^2 - 2p`. -/
def t2 {R : Type*} [CommRing R] (p t : R) : R := t ^ 2 - 2 * p

/-- Third Frobenius trace `t_3 = t^3 - 3pt`. -/
def t3 {R : Type*} [CommRing R] (p t : R) : R := t ^ 3 - 3 * p * t

/-- Sixth Frobenius trace `t_6 = t_3^2 - 2p^3`. -/
def t6 {R : Type*} [CommRing R] (p t : R) : R := t3 p t ^ 2 - 2 * p ^ 3

/-- `N_1(p,t) = p + 1 - t`. -/
def N1 {R : Type*} [CommRing R] (p t : R) : R := p + 1 - t

/-- `N_2(p,t) = p^2 + 1 - t_2`. -/
def N2 {R : Type*} [CommRing R] (p t : R) : R := p ^ 2 + 1 - t2 p t

/-- `N_3(p,t) = p^3 + 1 - t_3`. -/
def N3 {R : Type*} [CommRing R] (p t : R) : R := p ^ 3 + 1 - t3 p t

/-- `N_6(p,t) = p^6 + 1 - t_6`. -/
def N6 {R : Type*} [CommRing R] (p t : R) : R := p ^ 6 + 1 - t6 p t

/-- Cubic cofactor `C_3(p,t) = p^2 - p + 1 + (p+1)t + t^2`. -/
def C3 {R : Type*} [CommRing R] (p t : R) : R :=
  p ^ 2 - p + 1 + (p + 1) * t + t ^ 2

/-- **`ECDLP.R390.H2`**: `t_6 = t_3^2 - 2p^3` and the complete sextic
factorizations `N_6 = N_3(p,t) N_3(p,-t) = N_2(p,t) C_3(p,t) C_3(p,-t)`. -/
theorem H2 {R : Type*} [CommRing R] (p t : R) :
    t6 p t = t3 p t ^ 2 - 2 * p ^ 3 ∧
    N6 p t = N3 p t * N3 p (-t) ∧
    N6 p t = N2 p t * C3 p t * C3 p (-t) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold t6; ring
  · unfold N6 N3 t6 t3; ring
  · unfold N6 N2 C3 t6 t3 t2; ring

end ECDLP.R390
