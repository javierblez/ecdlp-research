import Mathlib.Tactic

/-!
# T-9182 (`ECDLP.R417J0.H2`): Barreto-Naehrig exact `Φ₁₂(p)/r` hard-part base-`p` decomposition

Standalone zero-sorry Lean 4 + Mathlib formalization over arbitrary commutative rings `[CommRing R]`.
-/

namespace ECDLP.R417J0

section BNHardPart

/-- Barreto-Naehrig base-field prime polynomial `p(u) = 36u^4 + 36u^3 + 24u^2 + 6u + 1`. -/
def bnP2 {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- Barreto-Naehrig prime group-order polynomial `r(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1`. -/
def bnR2 {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Base-`p` coefficient `λ₀(u) = -36u^3 - 30u^2 - 18u - 2`. -/
def bnLam0 {R : Type*} [CommRing R] (u : R) : R :=
  -36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2

/-- Base-`p` coefficient `λ₁(u) = -36u^3 - 18u^2 - 12u + 1`. -/
def bnLam1 {R : Type*} [CommRing R] (u : R) : R :=
  -36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1

/-- Base-`p` coefficient `λ₂(u) = 6u^2 + 1` (equal to the BN Frobenius trace `t(u)`). -/
def bnLam2 {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 1

/-- Base-`p` hard-part final-exponentiation quotient
    `d_hard(u) = λ₀(u) + λ₁(u)*p(u) + λ₂(u)*p(u)^2 + p(u)^3`. -/
def bnDHard {R : Type*} [CommRing R] (u : R) : R :=
  bnLam0 u + bnLam1 u * bnP2 u + bnLam2 u * bnP2 u ^ 2 + bnP2 u ^ 3

/-- 12th cyclotomic polynomial `Φ₁₂(x) = x^4 - x^2 + 1`. -/
def phi12 {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 4 - x ^ 2 + 1

/--
**`ECDLP.R417J0.H2`**: Exact Barreto-Naehrig `Φ₁₂(p)/r` hard-part base-`p` factorization
over an arbitrary commutative ring `[CommRing R]`:
`r(u) * ((-36u^3 - 30u^2 - 18u - 2) + (-36u^3 - 18u^2 - 12u + 1)*p(u) + (6u^2 + 1)*p(u)^2 + p(u)^3) = p(u)^4 - p(u)^2 + 1`.
-/
theorem H2 {R : Type*} [CommRing R] (u : R) :
    bnR2 u *
      ((-36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2) +
        (-36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1) * bnP2 u +
        (6 * u ^ 2 + 1) * bnP2 u ^ 2 +
        bnP2 u ^ 3) =
    bnP2 u ^ 4 - bnP2 u ^ 2 + 1 := by
  unfold bnR2 bnP2
  ring

/-- Equivalent named-definition form `bnR2 u * bnDHard u = phi12 (bnP2 u)`. -/
theorem bn_phi12_eq_r_mul_dhard {R : Type*} [CommRing R] (u : R) :
    bnR2 u * bnDHard u = phi12 (bnP2 u) := by
  unfold bnDHard bnLam0 bnLam1 bnLam2 phi12
  exact H2 u

/-- Full `p^12 - 1` final-exponentiation factorization:
    `r(u) * ((p(u)^6 - 1) * (p(u)^2 + 1) * d_hard(u)) = p(u)^12 - 1`. -/
theorem bn_full_final_exp_factorization {R : Type*} [CommRing R] (u : R) :
    bnR2 u * ((bnP2 u ^ 6 - 1) * (bnP2 u ^ 2 + 1) * bnDHard u) =
    bnP2 u ^ 12 - 1 := by
  have hphi : bnR2 u * bnDHard u = bnP2 u ^ 4 - bnP2 u ^ 2 + 1 :=
    bn_phi12_eq_r_mul_dhard u
  calc
    bnR2 u * ((bnP2 u ^ 6 - 1) * (bnP2 u ^ 2 + 1) * bnDHard u)
        = (bnP2 u ^ 6 - 1) * (bnP2 u ^ 2 + 1) * (bnR2 u * bnDHard u) := by ring
    _ = (bnP2 u ^ 6 - 1) * (bnP2 u ^ 2 + 1) * (bnP2 u ^ 4 - bnP2 u ^ 2 + 1) := by rw [hphi]
    _ = bnP2 u ^ 12 - 1 := by ring

/-- Exact coefficient difference identity `λ₁(u) - λ₀(u) = 3 * (4u^2 + 2u + 1)`. -/
theorem bn_hard_coeff_diff {R : Type*} [CommRing R] (u : R) :
    bnLam1 u - bnLam0 u = 3 * (4 * u ^ 2 + 2 * u + 1) := by
  unfold bnLam1 bnLam0
  ring

/-- Integer divisibility corollaries over `ℤ`: `r(u) ∣ Φ₁₂(p(u))` and `r(u) ∣ (p(u)^12 - 1)`. -/
theorem bn_phi12_and_p12_dvd_int (u : ℤ) :
    bnR2 u ∣ (bnP2 u ^ 4 - bnP2 u ^ 2 + 1) ∧
    bnR2 u ∣ (bnP2 u ^ 12 - 1) := by
  refine ⟨⟨bnDHard u, (bn_phi12_eq_r_mul_dhard u).symm⟩,
    ⟨(bnP2 u ^ 6 - 1) * (bnP2 u ^ 2 + 1) * bnDHard u,
      (bn_full_final_exp_factorization u).symm⟩⟩

end BNHardPart

end ECDLP.R417J0
