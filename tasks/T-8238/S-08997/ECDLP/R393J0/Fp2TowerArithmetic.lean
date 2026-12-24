import Mathlib.Tactic

namespace ECDLP.R393J0

/--
Main theorem `ECDLP.R393J0.H1`: $\mathbb{F}_{p^2} = \mathbb{F}_p[u]/(u^2 + 1)$
2M complex squaring, 3M Karatsuba multiplication, and conjugate-norm inversion
identities over any `CommRing R` with `u^2 + 1 = 0`.
-/
theorem H1 {R : Type*} [CommRing R] (a b c d u : R) (hu : u ^ 2 + 1 = 0) :
    ((a + b * u) ^ 2 = (a + b) * (a - b) + (2 * a * b) * u) ∧
    ((a + b * u) * (c + d * u) =
      (a * c - b * d) + ((a + b) * (c + d) - a * c - b * d) * u) ∧
    ((a + b * u) * (a - b * u) = a ^ 2 + b ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination b ^ 2 * hu
  · linear_combination b * d * hu
  · linear_combination -b ^ 2 * hu

/--
Unconditional exact quotient-remainder polynomial identities modulo `u^2 + 1`
over any `CommRing R` (showing exact divisibility by `u^2 + 1` in `R[u]`).
-/
theorem fp2_exact_mod_u2_plus_1 {R : Type*} [CommRing R] (a b c d u : R) :
    ((a + b * u) ^ 2 - ((a + b) * (a - b) + (2 * a * b) * u) = b ^ 2 * (u ^ 2 + 1)) ∧
    ((a + b * u) * (c + d * u) -
      ((a * c - b * d) + ((a + b) * (c + d) - a * c - b * d) * u) = b * d * (u ^ 2 + 1)) ∧
    ((a + b * u) * (a - b * u) - (a ^ 2 + b ^ 2) = -b ^ 2 * (u ^ 2 + 1)) := by
  exact ⟨by ring, by ring, by ring⟩

/--
Brahmagupta–Fibonacci norm multiplicativity on `F_p[u]/(u^2 + 1)`:
`N((a + b*u)*(c + d*u)) = N(a + b*u) * N(c + d*u)`.
-/
theorem fp2_norm_multiplicative {R : Type*} [CommRing R] (a b c d : R) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  ring

/--
Field-level explicit conjugate-norm inversion in `F_{p^2}`:
for any `Field F` with `u^2 + 1 = 0` and nonzero norm `a^2 + b^2 ≠ 0`,
`(a / (a^2 + b^2)) + (-b / (a^2 + b^2)) * u` is the exact multiplicative inverse
of `a + b * u`.
-/
theorem fp2_explicit_norm_inverse {F : Type*} [Field F] (a b u : F)
    (hu : u ^ 2 + 1 = 0) (hN : a ^ 2 + b ^ 2 ≠ 0) :
    (a + b * u) * ((a / (a ^ 2 + b ^ 2)) + (-b / (a ^ 2 + b ^ 2)) * u) = 1 := by
  have hconj : (a + b * u) * (a - b * u) = a ^ 2 + b ^ 2 := (H1 a b a b u hu).2.2
  have hfactor : (a / (a ^ 2 + b ^ 2)) + (-b / (a ^ 2 + b ^ 2)) * u =
      (a - b * u) / (a ^ 2 + b ^ 2) := by
    field_simp [hN]
    ring
  rw [hfactor, ← mul_div_assoc, hconj, div_self hN]

/--
BLS12-381 quadratic non-residue multiplication by `ξ = 1 + u`:
`(a + b * u) * (1 + u) = (a - b) + (a + b) * u` (zero base-field multiplications).
-/
theorem fp2_mul_by_xi_one_plus_u {R : Type*} [CommRing R] (a b u : R)
    (hu : u ^ 2 + 1 = 0) :
    (a + b * u) * (1 + u) = (a - b) + (a + b) * u := by
  linear_combination b * hu

end ECDLP.R393J0
