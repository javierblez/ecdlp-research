import Mathlib.Tactic

/-!
# T-8583 (`ECDLP.R375.H3`): Bézout Discriminant Identity and Cubic Singularity Detection

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or syntax extensions) in namespace
`ECDLP.R375`.

For the short Weierstrass cubic `f(x) = x^3 + a*x + b`, derivative `f'(x) = 3*x^2 + a`,
and 3-division polynomial `psi3(x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`, this file proves
over any commutative ring `R`:
1. `12 * x * f(x) - f'(x)^2 = psi3(x)`.
2. `(27*b - 18*a*x) * f(x) + (6*a*x^2 - 9*b*x + 4*a^2) * f'(x) = 4*a^3 + 27*b^2`.
3. Smoothness corollary: if `4*a^3 + 27*b^2 ≠ 0`, then `f(x)` and `f'(x)` share no
   common root in `R` (contrapositively, any common root forces `4*a^3 + 27*b^2 = 0`).
4. Nodal (`a = -3*c^2, b = -2*c^3`) and cuspidal (`a = 0, b = 0`) singularity theorems:
   `4*a^3 + 27*b^2 = 0`, explicit repeated-root factorizations, and common roots of `f` and `f'`.
-/

namespace ECDLP.R375

/-- Cubic curve polynomial `f(x) = x^3 + a*x + b`. -/
def fPoly {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 3 + a * x + b

/-- Formal derivative `f'(x) = 3*x^2 + a`. -/
def fDeriv {R : Type*} [CommRing R] (a x : R) : R :=
  3 * x ^ 2 + a

/-- 3-division polynomial `psi3(x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Identity `12 * x * f(x) - f'(x)^2 = psi3(x)` over any `CommRing`. -/
theorem twelve_x_f_sub_fDeriv_sq {R : Type*} [CommRing R] (a b x : R) :
    12 * x * fPoly a b x - fDeriv a x ^ 2 = psi3 a b x := by
  dsimp only [fPoly, fDeriv, psi3]
  ring

/-- Bézout discriminant identity over any `CommRing`:
`(27*b - 18*a*x) * f(x) + (6*a*x^2 - 9*b*x + 4*a^2) * f'(x) = 4*a^3 + 27*b^2`. -/
theorem bezout_discriminant {R : Type*} [CommRing R] (a b x : R) :
    (27 * b - 18 * a * x) * fPoly a b x +
      (6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2) * fDeriv a x =
      4 * a ^ 3 + 27 * b ^ 2 := by
  dsimp only [fPoly, fDeriv]
  ring

/-- **T-8583 target theorem `ECDLP.R375.H3`**: packaged `psi3` and Bézout
discriminant identities over any commutative ring `R`. -/
theorem H3 {R : Type*} [CommRing R] (a b x : R) :
    12 * x * fPoly a b x - fDeriv a x ^ 2 = psi3 a b x ∧
    (27 * b - 18 * a * x) * fPoly a b x +
      (6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2) * fDeriv a x =
      4 * a ^ 3 + 27 * b ^ 2 :=
  ⟨twelve_x_f_sub_fDeriv_sq a b x, bezout_discriminant a b x⟩

/-- Any common root of `f` and `f'` forces `4*a^3 + 27*b^2 = 0`. -/
theorem common_root_implies_disc_zero {R : Type*} [CommRing R] (a b x : R)
    (hf : fPoly a b x = 0) (hf' : fDeriv a x = 0) :
    4 * a ^ 3 + 27 * b ^ 2 = 0 := by
  have h := bezout_discriminant a b x
  rw [hf, hf'] at h
  linear_combination -h

/-- Smoothness theorem: if `4*a^3 + 27*b^2 ≠ 0`, then `f` and `f'` share no common root. -/
theorem smooth_no_common_root {R : Type*} [CommRing R] (a b : R)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∀ x : R, ¬ (fPoly a b x = 0 ∧ fDeriv a x = 0) := by
  intro x ⟨hf, hf'⟩
  exact hdisc (common_root_implies_disc_zero a b x hf hf')

/-- Nodal singular cubic (`a = -3*c^2, b = -2*c^3`): vanishing discriminant,
factorization `(x + c)^2 * (x - 2*c)`, and common root `x = -c` of `f` and `f'`. -/
theorem nodal_singularity {R : Type*} [CommRing R] (c x : R) :
    4 * (-3 * c ^ 2) ^ 3 + 27 * (-2 * c ^ 3) ^ 2 = 0 ∧
    fPoly (-3 * c ^ 2) (-2 * c ^ 3) x = (x + c) ^ 2 * (x - 2 * c) ∧
    fPoly (-3 * c ^ 2) (-2 * c ^ 3) (-c) = 0 ∧
    fDeriv (-3 * c ^ 2) (-c) = 0 := by
  dsimp only [fPoly, fDeriv]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Cuspidal singular cubic (`a = 0, b = 0`): vanishing discriminant,
factorization `x^3`, and common root `x = 0` of `f` and `f'`. -/
theorem cuspidal_singularity {R : Type*} [CommRing R] (x : R) :
    4 * (0 : R) ^ 3 + 27 * (0 : R) ^ 2 = 0 ∧
    fPoly (0 : R) 0 x = x ^ 3 ∧
    fPoly (0 : R) 0 0 = 0 ∧
    fDeriv (0 : R) 0 = 0 := by
  dsimp only [fPoly, fDeriv]
  refine ⟨by ring, by ring, by ring, by ring⟩

end ECDLP.R375
