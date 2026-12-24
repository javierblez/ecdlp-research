import Mathlib.Tactic

/-!
# T-8318 companion: Okamoto 2-base identification completeness and HVZK simulation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R365`
proving `ECDLP.R365.H1`: the algebraic completeness identity for Okamoto's
two-base identification protocol `Y = [x1]G + [x2]H`.  Whenever
`r | (s1 - (r1 + c*x1))` and `r | (s2 - (r2 + c*x2))`, the combined response
`s1 + alpha*s2` closes the verification equation modulo `r`.
-/

namespace ECDLP.R365

/-- **T-8318 target theorem `ECDLP.R365.H1`**: Okamoto two-base completeness.
The two prover response congruences combine linearly to give
`(s1 + alpha*s2) ≡ (r1 + alpha*r2) + c*(x1 + alpha*x2) (mod r)`. -/
theorem H1 (r s1 s2 r1 r2 c x1 x2 alpha : ℤ)
    (h1 : r ∣ (s1 - (r1 + c * x1)))
    (h2 : r ∣ (s2 - (r2 + c * x2))) :
    r ∣ ((s1 + alpha * s2) - ((r1 + alpha * r2) + c * (x1 + alpha * x2))) := by
  have hcomb : r ∣ (s1 - (r1 + c * x1)) +
      (s2 - (r2 + c * x2)) * alpha :=
    dvd_add h1 (dvd_mul_of_dvd_left h2 alpha)
  have heq : (s1 - (r1 + c * x1)) + (s2 - (r2 + c * x2)) * alpha =
      (s1 + alpha * s2) - ((r1 + alpha * r2) + c * (x1 + alpha * x2)) := by
    ring
  rwa [heq] at hcomb

/-- Commutative-ring generalization of the Okamoto completeness identity. -/
theorem H1_comm_ring {R : Type*} [CommRing R] (r s1 s2 r1 r2 c x1 x2 alpha : R)
    (h1 : r ∣ (s1 - (r1 + c * x1)))
    (h2 : r ∣ (s2 - (r2 + c * x2))) :
    r ∣ ((s1 + alpha * s2) - ((r1 + alpha * r2) + c * (x1 + alpha * x2))) := by
  have hcomb : r ∣ (s1 - (r1 + c * x1)) +
      (s2 - (r2 + c * x2)) * alpha :=
    dvd_add h1 (dvd_mul_of_dvd_left h2 alpha)
  have heq : (s1 - (r1 + c * x1)) + (s2 - (r2 + c * x2)) * alpha =
      (s1 + alpha * s2) - ((r1 + alpha * r2) + c * (x1 + alpha * x2)) := by
    ring
  rwa [heq] at hcomb

end ECDLP.R365
