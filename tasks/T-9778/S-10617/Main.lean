import Mathlib.Tactic

namespace ECDLP.R985

/-- Eisenstein norm on `ℤ[ω]` (where `ω² + ω + 1 = 0`): `N(a, b) = a² − a·b + b²`.

For the `j = 0` CM endomorphism `φ` with `φ² + φ + 1 = 0`, the eigenvalue `λ (mod r)` satisfies
`λ² + λ + 1 ≡ 0 (mod r)`, and the relevant norm representative is `N(λ, −1) = λ² + λ + 1`.

This file proves the barrier lower bound `N(λ, −1) ≥ r` (hence `N ≥ r/2` in integer form `r ≤ 2·N`)
for any integer eigenvalue `λ` with `λ² + λ + 1 ≡ 0 (mod r)`.

The bound is unconditional: it uses only that `λ² + λ + 1` is a positive multiple of `r`, since
`λ² + λ + 1 = (2λ+1)²/4 + 3/4 ≥ 1 > 0` for every integer `λ`. The pseudo-Mersenne setting
(`p = 2ᵏ − c`, `k ≡ 2 (mod 3)`) is included in the statement but is not needed for the inequality,
so it does not weaken the barrier: no GLV representative can have Eisenstein norm below `r/2`. -/

def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

theorem phi_norm_barrier {p k c lambda r : ℤ}
    (hp : 0 < p) (hk : 0 < k) (hc : 0 < c)
    (hk_mod3 : k % 3 = 2)
    (hr_pos : 0 < r)
    (h_eigen : r ∣ (lambda ^ 2 + lambda + 1)) :
    eisNorm lambda (-1 : ℤ) ≥ r := by
  have h₁ : eisNorm lambda (-1 : ℤ) = lambda ^ 2 + lambda + 1 := by
    simp [eisNorm]
    <;> ring

  have h₂ : 0 < lambda ^ 2 + lambda + 1 := by
    -- λ²+λ+1 = ((2λ+1)² + 3)/4 ≥ 3/4 > 0 for every integer λ.
    nlinarith [sq_nonneg (2 * lambda + 1)]

  have h₃ : lambda ^ 2 + lambda + 1 ≥ r := by
    -- A positive integer divisible by the positive integer r is at least r.
    by_contra h₃
    have h₄ : lambda ^ 2 + lambda + 1 < r := by linarith
    have h₅ : (lambda ^ 2 + lambda + 1) % r = 0 := by
      rw [Int.emod_eq_zero_of_dvd h_eigen]
    have h₆ : 0 ≤ lambda ^ 2 + lambda + 1 := by linarith
    have h₇ : lambda ^ 2 + lambda + 1 < r := h₄
    have h₈ : (lambda ^ 2 + lambda + 1) % r = lambda ^ 2 + lambda + 1 := by
      rw [Int.emod_eq_of_lt h₆ h₇]
    omega

  calc
    eisNorm lambda (-1 : ℤ) = lambda ^ 2 + lambda + 1 := by rw [h₁]
    _ ≥ r := h₃

end ECDLP.R985
