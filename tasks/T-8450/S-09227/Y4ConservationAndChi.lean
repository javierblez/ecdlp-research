import Mathlib.Tactic

/-!
# T-8450 companion: exact Y^4 conservation and half-line indicator cancellation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, custom axioms,
`native_decide`, `#` commands, or custom syntax) in namespace
`ECDLP.TateTheta` proving two foundational Tate-theta identities:

1. **Exact Y^4 conservation law** (`y4_conservation`): for any base
   `B ≥ 2`, depth `g ≥ 1`, `Y = B^g`, and redundant layer parameter
   `m ∈ {0, ..., 2g}`, with dual frequency count `N_f = B^(2m)` and residual
   width `W = B^(2g - m)`, one has `N_f * W^2 = Y^4`.
2. **Exact half-line indicator sign cancellation** (`chi_half_line_sign`):
   for all integers `nu, k`, with
   `chi nu k = 1_{nu ≥ 0} - 1_{k < 0}`, one has
   `chi nu k = (1/2) * (sgn(nu + 1/2) + sgn(k + 1/2))`
   (as rational numbers), together with the integer identity
   `2 * chi nu k = sgnStep nu + sgnStep k`.
-/

namespace ECDLP.TateTheta

/-- Total embedding size `Y = B^g`. -/
def Ysize (B g : ℕ) : ℕ := B ^ g

/-- Dual frequency count `N_f = B^(2m)`. -/
def Nfreq (B m : ℕ) : ℕ := B ^ (2 * m)

/-- Residual width `W = B^(2g - m)`. -/
def Wres (B g m : ℕ) : ℕ := B ^ (2 * g - m)

/-- **T-8450 target theorem (Y^4 conservation law)**: for integer base
`B ≥ 2`, depth `g ≥ 1`, and redundant layer parameter `0 ≤ m ≤ 2g`,
`N_f * W^2 = Y^4` identically. -/
theorem y4_conservation (B g m : ℕ) (_hB : 2 ≤ B) (_hg : 1 ≤ g)
    (hm : m ≤ 2 * g) :
    Nfreq B m * (Wres B g m) ^ 2 = (Ysize B g) ^ 4 := by
  unfold Nfreq Wres Ysize
  rw [← pow_mul, ← pow_add, ← pow_mul]
  congr 1
  omega

/-- Integer indicator `chi(nu,k) = 1_{nu ≥ 0} - 1_{k < 0}`. -/
def chi (nu k : ℤ) : ℤ :=
  (if 0 ≤ nu then (1 : ℤ) else 0) - (if k < 0 then (1 : ℤ) else 0)

/-- Integer sign of `n + 1/2`: `+1` when `n ≥ 0`, `-1` when `n < 0`. -/
def sgnHalf (n : ℤ) : ℚ :=
  if (0 : ℚ) < (n : ℚ) + (1 / 2) then (1 : ℚ) else -1

/-- Integer sign step of `n`: `+1` when `n ≥ 0`, `-1` when `n < 0`. -/
def sgnStep (n : ℤ) : ℤ :=
  if 0 ≤ n then (1 : ℤ) else -1

lemma sgnHalf_eq_signStep (n : ℤ) :
    sgnHalf n = (if 0 ≤ n then (1 : ℚ) else -1) := by
  unfold sgnHalf
  by_cases hn : 0 ≤ n
  · have hnq : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    split_ifs with h
    · simp
    · have hle : (n : ℚ) + (1 / 2) ≤ 0 := le_of_not_gt h
      exfalso
      linarith
  · have hnlt : n < 0 := by omega
    have hnle : n ≤ -1 := by omega
    have hnq : (n : ℚ) ≤ (-1 : ℚ) := by exact_mod_cast hnle
    split_ifs with h
    · exfalso
      linarith
    · simp

/-- Equivalent exact integer form without fractions:
`2 * chi(nu,k) = sgnStep nu + sgnStep k` for all `nu, k ∈ ℤ`. -/
theorem two_chi_eq_sign_sum (nu k : ℤ) :
    2 * chi nu k = sgnStep nu + sgnStep k := by
  unfold chi sgnStep
  by_cases hnu : 0 ≤ nu
  · by_cases hk : k < 0
    · have hk0 : ¬ 0 ≤ k := by omega
      simp [hnu, hk, hk0]
    · have hk0 : 0 ≤ k := by omega
      simp [hnu, hk, hk0]
  · by_cases hk : k < 0
    · have hk0 : ¬ 0 ≤ k := by omega
      simp [hnu, hk, hk0]
    · have hk0 : 0 ≤ k := by omega
      simp [hnu, hk, hk0]

/-- **T-8450 target theorem (exact half-line indicator cancellation)**:
for all `nu, k ∈ ℤ`,
`chi(nu,k) = (1/2) * (sgn(nu + 1/2) + sgn(k + 1/2))`. -/
theorem chi_half_line_sign (nu k : ℤ) :
    (chi nu k : ℚ) =
      (1 / 2 : ℚ) * (sgnHalf nu + sgnHalf k) := by
  rw [sgnHalf_eq_signStep nu, sgnHalf_eq_signStep k]
  have h2 : (2 : ℚ) * (chi nu k : ℚ) =
      (if 0 ≤ nu then (1 : ℚ) else -1) +
        (if 0 ≤ k then (1 : ℚ) else -1) := by
    have hi := two_chi_eq_sign_sum nu k
    have hcast : ((2 * chi nu k : ℤ) : ℚ) =
        ((sgnStep nu + sgnStep k : ℤ) : ℚ) := by rw [hi]
    push_cast at hcast
    simpa [sgnStep] using hcast
  linarith

end ECDLP.TateTheta
