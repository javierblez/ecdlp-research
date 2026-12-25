import Mathlib.Tactic

/-!
# T-8999 (`ECDLP.R387.H2`): 3-division polynomial identity and horizontal
`sqrt(-3)` 3-isogeny specialization

Standalone Lean 4 + Mathlib formalization over any commutative ring.
-/

namespace ECDLP.R387

/-- Short Weierstrass 3-division polynomial `psi_3(x)` for
`y^2 = x^3 + a*x + b`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Horizontal specialization numerator `X_n = x^3 + 4*b`. -/
def Xspec {R : Type*} [CommRing R] (x b : R) : R :=
  x ^ 3 + 4 * b

/-- Horizontal specialization numerator `Y_n = y*(x^3 - 8*b)`. -/
def Yspec {R : Type*} [CommRing R] (x y b : R) : R :=
  y * (x ^ 3 - 8 * b)

/-- **`ECDLP.R387.H2`**:
1. `(3r^2 + a)^2 - 12 r s^2 = -psi_3(r)` whenever `s^2 = r^3 + a r + b`;
2. `psi_3(0) = 0` for `a=0, r=0`;
3. specializing Velu's 3-isogeny to `a=0, r=0, s^2=b` yields
   `X_n = x^3 + 4b`, `Y_n = y(x^3 - 8b)` and cleared curve equation
   `Y_n^2 = X_n^3 - 27 b x^6`. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ (a b r s : R), s ^ 2 = r ^ 3 + a * r + b →
      (3 * r ^ 2 + a) ^ 2 - 12 * r * s ^ 2 = -psi3 a b r) ∧
    (∀ (b : R), psi3 0 b 0 = 0) ∧
    (∀ (x y b : R), y ^ 2 = x ^ 3 + b →
      (Yspec x y b) ^ 2 = (Xspec x b) ^ 3 - 27 * b * x ^ 6) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b r s hs
    rw [hs]
    unfold psi3
    ring
  · intro b
    unfold psi3
    ring
  · intro x y b hy
    unfold Xspec Yspec
    linear_combination (x ^ 3 - 8 * b) ^ 2 * hy

end ECDLP.R387
