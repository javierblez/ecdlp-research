import Mathlib.Tactic

/-!
# T-8334 companion: F_{p^2} Frobenius conjugation law u^{4m+3} = -u for p = 3 mod 4

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R401J0`
proving `ECDLP.R401J0.H1`: for all `m : ℕ` and any commutative ring with
`u^2 = -1`, `u^(4m+3) = -u`, `(a + b*u) + (a - b*u) = 2*a`, and
`(a + b*u)*(a - b*u) = a^2 + b^2`.
-/

namespace ECDLP.R401J0

/-- **T-8334 target theorem `ECDLP.R401J0.H1`**: Frobenius conjugation
identities in a quadratic extension with `u^2 = -1`. -/
theorem H1 {R : Type*} [CommRing R] (u a b : R) (hu : u ^ 2 = -1) (m : ℕ) :
    u ^ (4 * m + 3) = -u ∧
    (a + b * u) + (a - b * u) = 2 * a ∧
    (a + b * u) * (a - b * u) = a ^ 2 + b ^ 2 := by
  have hu4 : u ^ 4 = 1 := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hu]
      _ = 1 := by norm_num
  have hpow : u ^ (4 * m + 3) = -u := by
    induction m with
    | zero =>
      have h3 : u ^ 3 = -u := by linear_combination u * hu
      simpa using h3
    | succ m ih =>
      rw [show 4 * (m + 1) + 3 = (4 * m + 3) + 4 by ring, pow_add, ih, hu4]
      ring
  refine ⟨hpow, ?_, ?_⟩
  · ring
  · linear_combination -b ^ 2 * hu

/-- Conjugation fixes the real part and negates the imaginary part:
`(a + b*u) + (a - b*u) = 2*a` and norm `(a + b*u)*(a - b*u) = a^2 + b^2`. -/
theorem frobenius_conjugation {R : Type*} [CommRing R] (u a b : R)
    (hu : u ^ 2 = -1) :
    (a + b * u) + (a - b * u) = 2 * a ∧
    (a + b * u) * (a - b * u) = a ^ 2 + b ^ 2 := by
  refine ⟨by ring, ?_⟩
  linear_combination -b ^ 2 * hu

end ECDLP.R401J0
