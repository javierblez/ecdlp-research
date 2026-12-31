import Mathlib
import Mathlib.Tactic.Ring

open Int

/-- ECDLP.R1016.H1 — Eisenstein ℤ[ω] norm on prime-order j = 0 CM curves.

For E_b / 𝔽_p : y² = x³ + b (a = 0) over a pseudo-Mersenne prime p = 2ᵏ - c ≡ 1 (mod 3)
with prime order r = #E_b(𝔽_p) > 3, cofactor h = 1, and order-3 endomorphism
φ(x, y) = (βx, y) with β² + β + 1 = 0 (so φ² + φ + 1 = 0), the scalar ring is the
Eisenstein ring ℤ[ω], ω² + ω + 1 = 0, with norm

  N(a, b) = a² - ab + b²   for α = a + bω ∈ ℤ[ω].

This file formalizes ECDLP.R1016.H1: the exact norm quadratic form, exact norm
multiplicativity, and G₆ = ⟨-1, ω⟩ unit invariance. All proofs are zero-sorry ring
identities over ℤ, verified by the Lean 4 kernel with only standard axioms
(propext, Classical.choice, Quot.sound).

Connection to scalar decomposition: for Q = [n]P with n ∈ ℤ/rℤ, GLV decomposition
writes n = n₁ + n₂λ (mod r) with λ² + λ + 1 = 0 (mod r), i.e. n = n₁ + n₂ω in
ℤ[ω]/(r). The norm N(n₁, n₂) bounds the size of the GLV vector, and G₆ unit
invariance collapses scalar-norm equivalence classes by at most the constant factor
6 = |G₆| — a constant, not an o(√r) improvement over the calibrated √6 order-6
Pollard-rho baseline. -/

-- Eisenstein norm on ℤ[ω]: N(a, b) = a² - ab + b²
def eisNorm (a b : ℤ) : ℤ := a * a - a * b + b * b

-- H1a: 4 N(a, b) = (2a - b)² + 3 b²  (exact quadratic-form identity)
theorem H1_norm_identity (a b : ℤ) :
  4 * eisNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  unfold eisNorm
  ring_nf
  <;> linarith

-- H1b: exact multiplicativity N((a+bω)(c+dω)) = N(a,b) N(c,d).
-- Since ω² = -1 - ω, we have (a+bω)(c+dω) = (ac - bd) + (ad + bc - bd)ω.
theorem H1_multiplicativity (a b c d : ℤ) :
  eisNorm (a * c - b * d) (a * d + b * c - b * d) = eisNorm a b * eisNorm c d := by
  unfold eisNorm
  ring_nf
  <;> linarith

-- H1c: invariance under negation -1 ∈ G₆
theorem H1_unit_invariance_neg (a b : ℤ) :
  eisNorm (-a) (-b) = eisNorm a b := by
  unfold eisNorm
  ring_nf
  <;> linarith

-- H1d: invariance under ω-multiplication ω·(a+bω) = -b + (a-b)ω, ω ∈ G₆
theorem H1_unit_invariance_omega (a b : ℤ) :
  eisNorm (-b) (a - b) = eisNorm a b := by
  unfold eisNorm
  ring_nf
  <;> linarith

-- H1e: combined G₆ unit invariance for the two generators -1 and ω.
-- Since G₆ = ⟨-1, ω⟩ = {±1, ±ω, ±ω²} (six units of norm 1), these two generator
-- invariances imply invariance under the whole unit group.
theorem H1_g6_unit_invariance (a b : ℤ) :
  eisNorm (-a) (-b) = eisNorm a b ∧ eisNorm (-b) (a - b) = eisNorm a b := by
  exact ⟨H1_unit_invariance_neg a b, H1_unit_invariance_omega a b⟩
