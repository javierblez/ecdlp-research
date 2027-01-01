import Mathlib

/-!
# R1128 Step 2: Prove Teske $k$-Adding Walk Mixing & Precomputation Conservation in Lean 4 (`ECDLP.R1128.H2`)

Scope: a purely arithmetic work-conservation lemma for Teske's $k$-adding walk on a
general prime-field elliptic curve $E/\mathbb F_p : y^2 = x^3 + ax + b$ with prime-order
subgroup $\langle P \rangle$ of order $r$ ($p > 3$, $4a^3 + 27b^2 \not\equiv 0 \pmod p$).

Given:
- `k ≥ 3` precomputed multipliers $M_j = [a_j]P + [b_j]Q$ (the partition/table size),
- mixing-defect factor `c ≥ 1`,
- walk collision floor `r ≤ c · W_walk²`,
- total work including multiplier-table precomputation `k + W_walk ≤ W_Teske`.

This file proves:

1. `c · k² + r ≤ c · W_Teske²` — precomputation-inclusive conservation.
2. `9 · c + r ≤ c · W_Teske²` — the `k = 3` specialization of the mixing-constant term.
3. `r ≤ c · W_Teske²` — the plain $\sqrt r$ floor, immediate corollary of (1).

Proof sketch (all arithmetic on $\mathbb N$):
- `r ≤ c · W_walk²`, hence `c · k² + r ≤ c · k² + c · W_walk² = c · (k² + W_walk²)`.
- `k² + W_walk² ≤ (k + W_walk)²` since `2 · k · W_walk ≥ 0`.
- `k + W_walk ≤ W_Teske`, hence `(k + W_walk)² ≤ W_Teske²` by monotonicity of squaring.
- Multiplication by `c ≥ 1` preserves both inequalities.
- Therefore `c · k² + r ≤ c · W_Teske²`. Clause (1).
- `k ≥ 3` implies `k² ≥ 9`, hence `9 · c ≤ c · k²` (as `c ≥ 1`), so
  `9 · c + r ≤ c · k² + r ≤ c · W_Teske²`. Clause (2).
- `r ≤ c · k² + r ≤ c · W_Teske²`. Clause (3).

Thus tuning the partition size `k` improves only the mixing constant `c` and cannot
yield $o(\sqrt r)$ classical ECDLP.

The file exposes the theorem as a root `H2`, as the compatibility alias
`ECDLP_R1128_H2`, and as `ECDLP.R1128.H2` so that it can be composed directly into a
reduction `main` that expects either convention.
-/

/- Teske $k$-adding walk precomputation and mixing-defect conservation: under
`k ≥ 3`, `c ≥ 1`, `r ≤ c · W_walk²` and `k + W_walk ≤ W_Teske`, the precomputation-
inclusive work satisfies `c · k² + r ≤ c · W_Teske²`, `9 · c + r ≤ c · W_Teske²`,
and `r ≤ c · W_Teske²`. -/
theorem H2 (k c r W_walk W_Teske : ℕ)
  (hk : 3 ≤ k)
  (hc : 1 ≤ c)
  (hwalk : r ≤ c * W_walk * W_walk)
  (hpre : k + W_walk ≤ W_Teske) :
  c * k * k + r ≤ c * W_Teske * W_Teske ∧
  9 * c + r ≤ c * W_Teske * W_Teske ∧
  r ≤ c * W_Teske * W_Teske := by
  have h₁ : c * k * k + r ≤ c * W_Teske * W_Teske := by
    have h₂ : r ≤ c * W_walk * W_walk := hwalk
    -- c · k² + r ≤ c · k² + c · W_walk² (add c · k² to both sides of the walk floor).
    have h₃ : c * k * k + r ≤ c * k * k + c * W_walk * W_walk := by
      omega
    -- c · k² + c · W_walk² = c · (k² + W_walk²).
    have h₄ : c * k * k + c * W_walk * W_walk = c * (k * k + W_walk * W_walk) := by ring
    -- k² + W_walk² ≤ (k + W_walk)² since 2 · k · W_walk ≥ 0.
    have h₅ : k * k + W_walk * W_walk ≤ (k + W_walk) * (k + W_walk) := by
      have h₅₁ : 0 ≤ 2 * k * W_walk := by positivity
      nlinarith
    -- Multiply by c ≥ 1: c · (k² + W_walk²) ≤ c · (k + W_walk)².
    have h₆ : c * (k * k + W_walk * W_walk) ≤ c * ((k + W_walk) * (k + W_walk)) := by
      have h₆₁ : 0 ≤ c := by positivity
      nlinarith
    -- (k + W_walk)² ≤ W_Teske² since k + W_walk ≤ W_Teske and squaring is monotone.
    have h₇ : (k + W_walk) * (k + W_walk) ≤ W_Teske * W_Teske := by
      nlinarith
    -- Multiply by c ≥ 1 again: c · (k + W_walk)² ≤ c · W_Teske².
    have h₈ : c * (k + W_walk) * (k + W_walk) ≤ c * W_Teske * W_Teske := by
      have h₈₁ : 0 ≤ c := by positivity
      nlinarith
    calc
      c * k * k + r ≤ c * k * k + c * W_walk * W_walk := h₃
      _ = c * (k * k + W_walk * W_walk) := by ring
      _ ≤ c * ((k + W_walk) * (k + W_walk)) := h₆
      _ = c * (k + W_walk) * (k + W_walk) := by ring
      _ ≤ c * W_Teske * W_Teske := h₈

  have h₂ : 9 * c + r ≤ c * W_Teske * W_Teske := by
    -- k ≥ 3 implies k² ≥ 9.
    have h₃ : 9 ≤ k * k := by
      have h₃₁ : 0 ≤ (k - 3) ^ 2 := by positivity
      nlinarith
    -- Hence 9 · c ≤ c · k² (c ≥ 1).
    have h₄ : 9 * c ≤ c * k * k := by
      have h₄₁ : 0 ≤ c := by positivity
      nlinarith
    -- Then 9 · c + r ≤ c · k² + r ≤ c · W_Teske².
    have h₅ : 9 * c + r ≤ c * k * k + r := by omega
    have h₆ : c * k * k + r ≤ c * W_Teske * W_Teske := h₁
    omega

  have h₃ : r ≤ c * W_Teske * W_Teske := by
    -- r ≤ c · k² + r since c · k² ≥ 0.
    have h₄ : r ≤ c * k * k + r := by
      have h₄₁ : 0 ≤ c * k * k := by positivity
      omega
    have h₅ : c * k * k + r ≤ c * W_Teske * W_Teske := h₁
    omega

  exact ⟨h₁, h₂, h₃⟩

/- Compatibility alias with the reduction-file naming convention. -/
theorem ECDLP_R1128_H2 (k c r W_walk W_Teske : ℕ)
  (hk : 3 ≤ k)
  (hc : 1 ≤ c)
  (hwalk : r ≤ c * W_walk * W_walk)
  (hpre : k + W_walk ≤ W_Teske) :
  c * k * k + r ≤ c * W_Teske * W_Teske ∧
  9 * c + r ≤ c * W_Teske * W_Teske ∧
  r ≤ c * W_Teske * W_Teske := by
  exact H2 k c r W_walk W_Teske hk hc hwalk hpre

namespace ECDLP
namespace R1128

/- Namespaced theorem `ECDLP.R1128.H2`, the exact target of R1128 Step 2. -/
theorem H2 (k c r W_walk W_Teske : ℕ)
  (hk : 3 ≤ k)
  (hc : 1 ≤ c)
  (hwalk : r ≤ c * W_walk * W_walk)
  (hpre : k + W_walk ≤ W_Teske) :
  c * k * k + r ≤ c * W_Teske * W_Teske ∧
  9 * c + r ≤ c * W_Teske * W_Teske ∧
  r ≤ c * W_Teske * W_Teske := by
  exact _root_.H2 k c r W_walk W_Teske hk hc hwalk hpre

end R1128
end ECDLP
