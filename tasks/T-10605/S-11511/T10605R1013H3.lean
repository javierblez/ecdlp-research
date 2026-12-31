import Mathlib

/-!
# T-10605: Lean 4 forced 3-divisibility of quadratic-twist order (`ECDLP.R1013.H3`)

This file proves `ECDLP.R1013.H3` with zero `sorry` and zero custom axioms.

For prime-order $j = 0$ CM curves $E_b / \mathbb{F}_p : y^2 = x^3 + b$ with:
- $p = 2^k - c \equiv 1 \pmod 6$ (pseudo-Mersenne prime)
- $b \in \mathbb{F}_p^*$
- Prime order $r = \#E_b(\mathbb{F}_p) \equiv 1 \pmod 6$ with $r > 3$
- Order-3 endomorphism $\phi(x, y) = (\beta x, y)$ where $\beta^2 + \beta + 1 \equiv 0 \pmod p$

The quadratic twist $E_b^d / \mathbb{F}_p$ (for any non-square $d \in \mathbb{F}_p^*$) has order:
$$N_{\mathrm{twist}} = 2(p + 1) - r$$

This theorem proves that $N_{\mathrm{twist}} \equiv 3 \pmod 6$ and $3 \mid N_{\mathrm{twist}}$.

The proof is purely arithmetic: since $p \equiv 1 \pmod 6$ and $r \equiv 1 \pmod 6$,
we have $p = 6m + 1$ and $r = 6n + 1$ for some $m, n \in \mathbb{N}$.
Then $N_{\mathrm{twist}} = 2(6m + 2) - (6n + 1) = 12m + 4 - 6n - 1 = 6(2m - n) + 3 = 3(4m - 2n + 1)$,
which is divisible by 3 and congruent to 3 modulo 6.
-/

namespace ECDLP.R1013

/-! ## Main theorem H3: Forced 3-divisibility of the quadratic-twist order -/

section Arithmetic

theorem H3 (p r : ℕ) (hp : p % 6 = 1) (hr : r % 6 = 1) (hr_gt : 3 < r) (h_ge : 2 * (p + 1) ≥ r) :
    (2 * (p + 1) - r) % 6 = 3 ∧ 3 ∣ (2 * (p + 1) - r) := by
  have h₁ : (2 * (p + 1) - r) % 6 = 3 := by
    have h₂ : p % 6 = 1 := hp
    have h₃ : r % 6 = 1 := hr
    have h₄ : (2 * (p + 1)) % 6 = 4 := by
      have h₅ : (p + 1) % 6 = 2 := by omega
      omega
    have h₅ : (2 * (p + 1) - r) % 6 = 3 := by
      have h₆ : 2 * (p + 1) ≥ r := h_ge
      omega
    exact h₅
  
  have h₂ : 3 ∣ (2 * (p + 1) - r) := by
    have h₃ : p % 6 = 1 := hp
    have h₄ : r % 6 = 1 := hr
    have h₅ : (2 * (p + 1) - r) % 3 = 0 := by
      have h₆ : p % 3 = 1 := by omega
      have h₇ : r % 3 = 1 := by omega
      have h₈ : (2 * (p + 1)) % 3 = 1 := by omega
      have h₉ : 2 * (p + 1) ≥ r := h_ge
      omega
    omega
  
  exact ⟨h₁, h₂⟩

/-- Alternative statement using Nat.ModEq for clarity -/
theorem H3_modEq (p r : ℕ) (hp : p % 6 = 1) (hr : r % 6 = 1) (hr_gt : 3 < r) (h_ge : 2 * (p + 1) ≥ r) :
    (2 * (p + 1) - r) ≡ 3 [MOD 6] ∧ 3 ∣ (2 * (p + 1) - r) := by
  have h₁ : (2 * (p + 1) - r) % 6 = 3 ∧ 3 ∣ (2 * (p + 1) - r) := H3 p r hp hr hr_gt h_ge
  have h₂ : (2 * (p + 1) - r) ≡ 3 [MOD 6] := by
    rw [Nat.ModEq]
    omega
  exact ⟨h₂, h₁.2⟩

/-- Arithmetic core lemma: if p ≡ 1 (mod 6) and r ≡ 1 (mod 6) and 2(p+1) ≥ r, then 2(p+1) - r ≡ 3 (mod 6) -/
lemma twist_order_mod_six (p r : ℕ) (hp : p % 6 = 1) (hr : r % 6 = 1) (hr_gt : 3 < r) (h_ge : 2 * (p + 1) ≥ r) :
    (2 * (p + 1) - r) % 6 = 3 := by
  have h₁ : (2 * (p + 1) - r) % 6 = 3 ∧ 3 ∣ (2 * (p + 1) - r) := H3 p r hp hr hr_gt h_ge
  exact h₁.1

/-- Arithmetic core lemma: if p ≡ 1 (mod 6) and r ≡ 1 (mod 6) and 2(p+1) ≥ r, then 3 ∣ (2(p+1) - r) -/
lemma three_dvd_twist_order (p r : ℕ) (hp : p % 6 = 1) (hr : r % 6 = 1) (hr_gt : 3 < r) (h_ge : 2 * (p + 1) ≥ r) :
    3 ∣ (2 * (p + 1) - r) := by
  have h₁ : (2 * (p + 1) - r) % 6 = 3 ∧ 3 ∣ (2 * (p + 1) - r) := H3 p r hp hr hr_gt h_ge
  exact h₁.2

end Arithmetic

end ECDLP.R1013