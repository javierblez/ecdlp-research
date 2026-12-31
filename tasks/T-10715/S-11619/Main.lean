import Mathlib
import Mathlib.Tactic

open Nat

namespace ECDLP.R1017

/-- `ECDLP.R1017.H1` — GLV 2D Eisenstein scalar-box covering floor.

Target family (stated explicitly):
  * $E_b / \mathbb{F}_p : y^2 = x^3 + b$, $a = 0$, $b \in \mathbb{F}_p^*$
  * pseudo-Mersenne prime $p = 2^k - c \equiv 1 \pmod 3$
  * prime order $r = \#E_b(\mathbb{F}_p) > 3$, cofactor $h = 1$
  * order-$3$ endomorphism $\phi(x, y) = (\beta x, y)$, $\beta^2 + \beta + 1 \equiv 0 \pmod p$
  * $\phi(P) = [\lambda]P$, $\lambda^2 + \lambda + 1 \equiv 0 \pmod r$
  * $G_6 = \langle -1, \phi \rangle$ of order $6$ acting freely on the $(r-1)/6$ non-identity $G_6$-orbits.

Statement (formalized over $\mathbb{N}$, with $r - 1$ using Nat subtraction):
  If a box $[-B_1, B_1] \times [-B_2, B_2]$ covers the orbits via
    $6 \cdot (2B_1 + 1)(2B_2 + 1) \geq r - 1$,
  then $6 \cdot (B_1 + B_2 + 1)^2 \geq r - 1$; for balanced boxes $B_1 = B_2 = B$,
    $6 \cdot (2B + 1)^2 \geq r - 1$.

Proof:
  Integer AM-GM: with $x = 2B_1 + 1$ and $y = 2B_2 + 1$, $(x + y)^2 \geq 4xy$ since
  $(x - y)^2 \geq 0$. As $x + y = 2(B_1 + B_2 + 1)$,
  $4(B_1 + B_2 + 1)^2 \geq 4(2B_1 + 1)(2B_2 + 1)$, so
  $(B_1 + B_2 + 1)^2 \geq (2B_1 + 1)(2B_2 + 1)$ and hence
  $6(B_1 + B_2 + 1)^2 \geq 6(2B_1 + 1)(2B_2 + 1) \geq r - 1$.

Complexity meaning: the 2D GLV decomposition cannot compress the per-coordinate box
below $\Omega(\sqrt r)$, matching the calibrated $\sqrt 6$ order-$6$ Pollard-rho baseline. -/

theorem H1 {r B1 B2 : ℕ} (h : 6 * (2 * B1 + 1) * (2 * B2 + 1) ≥ r - 1) :
    6 * (B1 + B2 + 1) ^ 2 ≥ r - 1 := by
  have h₁ : ∀ (x y : ℕ), x ^ 2 + y ^ 2 ≥ 2 * x * y := by
    intro x y
    cases' le_total x y with hxy hxy
    · -- x ≤ y, write y = x + d
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      nlinarith [sq_nonneg d]
    · -- y ≤ x, write x = y + d
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      nlinarith [sq_nonneg d]
  have h₂ : (2 * B1 + 1 : ℕ) ^ 2 + (2 * B2 + 1 : ℕ) ^ 2 ≥ 2 * (2 * B1 + 1) * (2 * B2 + 1) := by
    exact h₁ (2 * B1 + 1) (2 * B2 + 1)
  have h₃ : (2 * B1 + 1 + (2 * B2 + 1)) ^ 2 ≥ 4 * ((2 * B1 + 1) * (2 * B2 + 1)) := by
    calc
      (2 * B1 + 1 + (2 * B2 + 1)) ^ 2 = (2 * B1 + 1) ^ 2 + 2 * (2 * B1 + 1) * (2 * B2 + 1) + (2 * B2 + 1) ^ 2 := by ring
      _ ≥ 4 * ((2 * B1 + 1) * (2 * B2 + 1)) := by linarith [h₂]
  have h₄ : 2 * B1 + 1 + (2 * B2 + 1) = 2 * (B1 + B2 + 1) := by ring
  have h₅ : (2 * (B1 + B2 + 1)) ^ 2 = 4 * (B1 + B2 + 1) ^ 2 := by ring
  have h₆ : 4 * (B1 + B2 + 1) ^ 2 ≥ 4 * ((2 * B1 + 1) * (2 * B2 + 1)) := by
    calc
      4 * (B1 + B2 + 1) ^ 2 = (2 * (B1 + B2 + 1)) ^ 2 := by ring
      _ = (2 * B1 + 1 + (2 * B2 + 1)) ^ 2 := by rw [h₄]
      _ ≥ 4 * ((2 * B1 + 1) * (2 * B2 + 1)) := h₃
  have h₇ : (B1 + B2 + 1) ^ 2 ≥ (2 * B1 + 1) * (2 * B2 + 1) := by
    by_contra! h₈
    have h₉ : (B1 + B2 + 1) ^ 2 < (2 * B1 + 1) * (2 * B2 + 1) := by linarith
    have h₁₀ : (B1 + B2 + 1) ^ 2 + 1 ≤ (2 * B1 + 1) * (2 * B2 + 1) := by omega
    have h₁₁ : 4 * ((B1 + B2 + 1) ^ 2 + 1) ≤ 4 * ((2 * B1 + 1) * (2 * B2 + 1)) := by
      exact Nat.mul_le_mul_left 4 h₁₀
    have h₁₂ : 4 * ((B1 + B2 + 1) ^ 2 + 1) = 4 * (B1 + B2 + 1) ^ 2 + 4 := by ring
    rw [h₁₂] at h₁₁
    have h₁₃ : 4 * ((2 * B1 + 1) * (2 * B2 + 1)) ≤ 4 * (B1 + B2 + 1) ^ 2 := by linarith [h₆]
    linarith
  have h₈ : 6 * (B1 + B2 + 1) ^ 2 ≥ 6 * ((2 * B1 + 1) * (2 * B2 + 1)) := by
    exact Nat.mul_le_mul_left 6 h₇
  calc
    6 * (B1 + B2 + 1) ^ 2 ≥ 6 * ((2 * B1 + 1) * (2 * B2 + 1)) := h₈
    _ = 6 * (2 * B1 + 1) * (2 * B2 + 1) := by ring
    _ ≥ r - 1 := h

/-- Balanced corollary of `H1`: for $B_1 = B_2 = B$, the covering floor becomes
  $6 \cdot (2B + 1)^2 \geq r - 1$, i.e. the per-coordinate radius $B$ satisfies
  $B = \Omega(\sqrt r)$ and cannot be compressed below the $\sqrt 6$ Pollard-rho scale. -/
theorem H1_balanced {r B : ℕ} (h : 6 * (2 * B + 1) * (2 * B + 1) ≥ r - 1) :
    6 * (2 * B + 1) ^ 2 ≥ r - 1 := by
  have h₁ : 6 * (B + B + 1) ^ 2 ≥ r - 1 := H1 h
  have h₂ : B + B + 1 = 2 * B + 1 := by ring
  calc
    6 * (2 * B + 1) ^ 2 = 6 * (B + B + 1) ^ 2 := by rw [h₂] <;> ring_nf
    _ ≥ r - 1 := h₁

/-- Composed statement: the GLV 2D Eisenstein scalar-box covering floor holds for
  arbitrary boxes and hence for balanced boxes. -/
theorem main {r B1 B2 : ℕ} (h : 6 * (2 * B1 + 1) * (2 * B2 + 1) ≥ r - 1) :
    6 * (B1 + B2 + 1) ^ 2 ≥ r - 1 := by exact H1 h
