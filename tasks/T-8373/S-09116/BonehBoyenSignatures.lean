import Mathlib.Tactic

/-!
# T-8373 companion: Boneh-Boyen short-signature verification and cross-signature identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R369`
proving `ECDLP.R369.H1`: from `r | (s1*(x+m1)-1)` and `r | (s2*(x+m2)-1)`,
prove `r | (s1*x + s1*m1 - 1)` and the cross-signature identity
`r | ((s2 - s1) + s1*s2*(m2 - m1))`.
-/

namespace ECDLP.R369

/-- **T-8373 target theorem `ECDLP.R369.H1`**: Boneh-Boyen verification
rearrangement and two-message cross-signature identity. -/
theorem H1 {R : Type*} [CommRing R] (r s1 s2 x m1 m2 : R)
    (h1 : r ∣ (s1 * (x + m1) - 1))
    (h2 : r ∣ (s2 * (x + m2) - 1)) :
    r ∣ (s1 * x + s1 * m1 - 1) ∧
    r ∣ ((s2 - s1) + s1 * s2 * (m2 - m1)) := by
  constructor
  · have heq : s1 * (x + m1) - 1 = s1 * x + s1 * m1 - 1 := by ring
    rwa [← heq]
  · have hcomb : r ∣ (-s2) * (s1 * (x + m1) - 1) +
        s1 * (s2 * (x + m2) - 1) :=
      dvd_add (dvd_mul_of_dvd_right h1 (-s2))
        (dvd_mul_of_dvd_right h2 s1)
    have heq : (-s2) * (s1 * (x + m1) - 1) +
        s1 * (s2 * (x + m2) - 1) =
        (s2 - s1) + s1 * s2 * (m2 - m1) := by ring
    rwa [heq] at hcomb

/-- Verification rearrangement: `r | (s*(x+m)-1)` implies
`r | (s*x + s*m - 1)`. -/
theorem bb_verify_rearrange {R : Type*} [CommRing R] (r s x m : R)
    (h : r ∣ (s * (x + m) - 1)) : r ∣ (s * x + s * m - 1) := by
  have heq : s * (x + m) - 1 = s * x + s * m - 1 := by ring
  rwa [heq] at h

/-- Cross-signature identity: two valid Boneh-Boyen verification equations
imply `r | ((s2-s1) + s1*s2*(m2-m1))`. -/
theorem bb_cross_identity {R : Type*} [CommRing R] (r s1 s2 x m1 m2 : R)
    (h1 : r ∣ (s1 * (x + m1) - 1))
    (h2 : r ∣ (s2 * (x + m2) - 1)) :
    r ∣ ((s2 - s1) + s1 * s2 * (m2 - m1)) :=
  (H1 r s1 s2 x m1 m2 h1 h2).2

end ECDLP.R369
