import Mathlib.Tactic

/-!
# T-9126 (`ECDLP.R390.H3`): supersingular `t = 0` square collapse and
CM discriminant square-scaling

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

/-- Sixth Frobenius trace `t_6 = t_3^2 - 2p^3`. -/
def t6 {R : Type*} [CommRing R] (p t : R) : R := t3 p t ^ 2 - 2 * p ^ 3

/-- `N_2(p,t) = p^2 + 1 - t_2`. -/
def N2 {R : Type*} [CommRing R] (p t : R) : R := p ^ 2 + 1 - t2 p t

/-- `N_4(p,t) = p^4 + 1 - t_4`. -/
def N4 {R : Type*} [CommRing R] (p t : R) : R := p ^ 4 + 1 - t4 p t

/-- `N_6(p,t) = p^6 + 1 - t_6`. -/
def N6 {R : Type*} [CommRing R] (p t : R) : R := p ^ 6 + 1 - t6 p t

/-- **`ECDLP.R390.H3`**:
1. supersingular `t = 0` square collapse:
   `N_2(p,0) = (p+1)^2`, `N_4(p,0) = (p^2-1)^2`, `N_6(p,0) = (p^3+1)^2`;
2. CM discriminant square scaling:
   `t_n^2 - 4p^n = c_n^2 (t^2 - 4p)` for `n = 2,3,4` with
   `c_2 = t`, `c_3 = t^2 - p`, `c_4 = t(t^2 - 2p)`. -/
theorem H3 {R : Type*} [CommRing R] :
    (∀ p : R,
      N2 p 0 = (p + 1) ^ 2 ∧
      N4 p 0 = (p ^ 2 - 1) ^ 2 ∧
      N6 p 0 = (p ^ 3 + 1) ^ 2) ∧
    (∀ p t : R,
      t2 p t ^ 2 - 4 * p ^ 2 = t ^ 2 * (t ^ 2 - 4 * p) ∧
      t3 p t ^ 2 - 4 * p ^ 3 =
        (t ^ 2 - p) ^ 2 * (t ^ 2 - 4 * p) ∧
      t4 p t ^ 2 - 4 * p ^ 4 =
        (t * (t ^ 2 - 2 * p)) ^ 2 * (t ^ 2 - 4 * p)) := by
  constructor
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · unfold N2 t2; ring
    · unfold N4 t4; ring
    · unfold N6 t6 t3; ring
  · intro p t
    refine ⟨?_, ?_, ?_⟩
    · unfold t2; ring
    · unfold t3; ring
    · unfold t4; ring

end ECDLP.R390
