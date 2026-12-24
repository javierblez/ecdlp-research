import Mathlib.Tactic

/-!
# T-8336 companion: p^2-Frobenius companion-matrix action on 4D GLS scalars

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R401J0`
proving `ECDLP.R401J0.H3`: `p^6 + 1 = (p^2 + 1) * Phi_12(p)` and the exact
companion-matrix identity
`(k0 + k1 p + k2 p^2 + k3 p^3) p^2 -
 ((-k2) + (-k3) p + (k0 + k2) p^2 + (k1 + k3) p^3) =
 (k2 + k3 p) * Phi_12(p)` with `Phi_12(p) = p^4 - p^2 + 1`.
-/

namespace ECDLP.R401J0

/-- 12th cyclotomic polynomial `Phi_12(p) = p^4 - p^2 + 1`. -/
def phi12 {R : Type*} [CommRing R] (p : R) : R :=
  p ^ 4 - p ^ 2 + 1

/-- **T-8336 target theorem `ECDLP.R401J0.H3`**: exact cyclotomic factorization
and companion-matrix shift identity for 4D GLS scalars modulo `Phi_12(p)`. -/
theorem H3 {R : Type*} [CommRing R] (p k0 k1 k2 k3 : R) :
    p ^ 6 + 1 = (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) ∧
    (k0 + k1 * p + k2 * p ^ 2 + k3 * p ^ 3) * p ^ 2 -
      ((-k2) + (-k3) * p + (k0 + k2) * p ^ 2 + (k1 + k3) * p ^ 3) =
      (k2 + k3 * p) * (p ^ 4 - p ^ 2 + 1) := by
  constructor <;> ring

/-- Companion-matrix shift identity in terms of `phi12`. -/
theorem companion_shift {R : Type*} [CommRing R] (p k0 k1 k2 k3 : R) :
    (k0 + k1 * p + k2 * p ^ 2 + k3 * p ^ 3) * p ^ 2 -
      ((-k2) + (-k3) * p + (k0 + k2) * p ^ 2 + (k1 + k3) * p ^ 3) =
      (k2 + k3 * p) * phi12 p := by
  dsimp only [phi12]
  ring

end ECDLP.R401J0
