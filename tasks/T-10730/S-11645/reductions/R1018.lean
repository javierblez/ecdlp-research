/-- 
ECDLP.R1018.H2: $G_6$-quotient $m = 2$ index-calculus work conservation

This module proves the work conservation inequalities for $m = 2$ index calculus on the
$(r - 1)/6$ non-identity $G_6$-orbits of prime-order $j = 0$ CM curves.

Given:
- Factor base of $F$ non-identity $G_6$-orbits ($6F$ points)
- Per-relation search work $W_{\mathrm{rel}}$ satisfying $6 F^2 W_{\mathrm{rel}} \ge r - 1$
- Relation-collection work $W_{\mathrm{collect}} \ge F W_{\mathrm{rel}}$
- Linear-algebra work $W_{\mathrm{la}} \ge F$
- Total work $W_{\mathrm{tot}} \ge W_{\mathrm{collect}} + W_{\mathrm{la}}$

Proves:
1. $6 F W_{\mathrm{collect}} \ge r - 1$
2. $6 W_{\mathrm{collect}} W_{\mathrm{la}} \ge r - 1$
3. $6 W_{\mathrm{tot}}^2 \ge 4(r - 1)$

This shows that factor-base balancing cannot beat $\Omega(\sqrt{r})$ against the 
calibrated $\sqrt{6}$ order-$6$ Pollard-rho baseline.
-/

namespace ECDLP.R1018

section H2
  variables (r F W_rel W_collect W_la W_tot : ℕ)

  hypothesis h_r_pos : 1 < r
  hypothesis h_F_pos : 0 < F
  hypothesis h_Wrel_pos : 0 < W_rel
  hypothesis h_Wcollect_pos : 0 < W_collect
  hypothesis h_Wla_pos : 0 < W_la
  hypothesis h_Wtot_pos : 0 < W_tot

  -- Core covering bound: 6 * F^2 * W_rel ≥ r - 1
  hypothesis h_cover : 6 * F ^ 2 * W_rel ≥ r - 1

  -- Collection work: W_collect ≥ F * W_rel
  hypothesis h_collect : W_collect ≥ F * W_rel

  -- Linear algebra work: W_la ≥ F
  hypothesis h_la : W_la ≥ F

  -- Total work: W_tot ≥ W_collect + W_la
  hypothesis h_total : W_tot ≥ W_collect + W_la

  /-- Theorem H2.1: 6 * F * W_collect ≥ r - 1 -/
  theorem h2_1 : 6 * F * W_collect ≥ r - 1 := by
    have h₁ : 6 * F * W_collect ≥ 6 * F * (F * W_rel) := by
      have h₁₁ : W_collect ≥ F * W_rel := h_collect
      have h₁₂ : 6 * F * W_collect ≥ 6 * F * (F * W_rel) := by
        have h₁₃ : 0 < 6 * F := by positivity
        nlinarith
      exact h₁₂
    have h₂ : 6 * F * (F * W_rel) = 6 * F ^ 2 * W_rel := by
      ring_nf
      <;> simp [mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    have h₃ : 6 * F * W_collect ≥ 6 * F ^ 2 * W_rel := by
      calc
        6 * F * W_collect ≥ 6 * F * (F * W_rel) := h₁
        _ = 6 * F ^ 2 * W_rel := by rw [h₂]
    have h₄ : 6 * F ^ 2 * W_rel ≥ r - 1 := h_cover
    calc
      6 * F * W_collect ≥ 6 * F ^ 2 * W_rel := h₃
      _ ≥ r - 1 := h₄

  /-- Theorem H2.2: 6 * W_collect * W_la ≥ r - 1 -/
  theorem h2_2 : 6 * W_collect * W_la ≥ r - 1 := by
    have h₁ : W_collect * W_la ≥ (F * W_rel) * F := by
      have h₁₁ : W_collect ≥ F * W_rel := h_collect
      have h₁₂ : W_la ≥ F := h_la
      have h₁₃ : 0 < F * W_rel := by positivity
      have h₁₄ : 0 < F := by positivity
      have h₁₅ : 0 < W_collect := by positivity
      have h₁₆ : 0 < W_la := by positivity
      nlinarith
    have h₂ : (F * W_rel) * F = F ^ 2 * W_rel := by
      ring_nf
      <;> simp [mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
    have h₃ : W_collect * W_la ≥ F ^ 2 * W_rel := by
      calc
        W_collect * W_la ≥ (F * W_rel) * F := h₁
        _ = F ^ 2 * W_rel := by rw [h₂]
    have h₄ : 6 * (W_collect * W_la) ≥ 6 * (F ^ 2 * W_rel) := by
      have h₄₁ : 0 < 6 := by norm_num
      nlinarith
    have h₅ : 6 * (F ^ 2 * W_rel) = 6 * F ^ 2 * W_rel := by ring
    have h₆ : 6 * (W_collect * W_la) ≥ 6 * F ^ 2 * W_rel := by
      calc
        6 * (W_collect * W_la) ≥ 6 * (F ^ 2 * W_rel) := h₄
        _ = 6 * F ^ 2 * W_rel := by rw [h₅]
    have h₇ : 6 * F ^ 2 * W_rel ≥ r - 1 := h_cover
    have h₈ : 6 * (W_collect * W_la) ≥ r - 1 := by
      calc
        6 * (W_collect * W_la) ≥ 6 * F ^ 2 * W_rel := h₆
        _ ≥ r - 1 := h₇
    have h₉ : 6 * W_collect * W_la = 6 * (W_collect * W_la) := by ring
    rw [h₉] at *
    exact h₈

  /-- Theorem H2.3: 6 * W_tot^2 ≥ 4 * (r - 1) -/
  theorem h2_3 : 6 * W_tot ^ 2 ≥ 4 * (r - 1) := by
    have h₁ : W_tot ≥ W_collect + W_la := h_total
    have h₂ : 0 < W_collect := by positivity
    have h₃ : 0 < W_la := by positivity
    have h₄ : (W_collect + W_la) ^ 2 ≥ 4 * (W_collect * W_la) := by
      have h₄₁ : 0 ≤ (W_collect - W_la) ^ 2 := by positivity
      have h₄₂ : (W_collect + W_la) ^ 2 = (W_collect - W_la) ^ 2 + 4 * (W_collect * W_la) := by
        cases' le_total W_collect W_la with h h <;>
          simp [Nat.sub_add_cancel, Nat.add_sub_cancel, pow_two, mul_comm, mul_assoc, mul_left_comm,
            Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.add_assoc] at h₄₁ ⊢ <;>
          ring_nf at h₄₁ ⊢ <;>
          nlinarith
      nlinarith
    have h₅ : W_tot ^ 2 ≥ (W_collect + W_la) ^ 2 := by
      exact Nat.pow_le_pow_of_le_left h₁ 2
    have h₆ : W_tot ^ 2 ≥ 4 * (W_collect * W_la) := by
      calc
        W_tot ^ 2 ≥ (W_collect + W_la) ^ 2 := h₅
        _ ≥ 4 * (W_collect * W_la) := h₄
    have h₇ : 6 * W_tot ^ 2 ≥ 6 * (4 * (W_collect * W_la)) := by
      have h₇₁ : 0 < 6 := by norm_num
      nlinarith
    have h₈ : 6 * (4 * (W_collect * W_la)) = 24 * (W_collect * W_la) := by ring
    have h₉ : 6 * W_tot ^ 2 ≥ 24 * (W_collect * W_la) := by
      calc
        6 * W_tot ^ 2 ≥ 6 * (4 * (W_collect * W_la)) := h₇
        _ = 24 * (W_collect * W_la) := by rw [h₈]
    have h₁₀ : 6 * W_collect * W_la ≥ r - 1 := h2_2
    have h₁₁ : 6 * (W_collect * W_la) ≥ r - 1 := by
      calc
        6 * (W_collect * W_la) = 6 * W_collect * W_la := by ring
        _ ≥ r - 1 := h₁₀
    have h₁₂ : 24 * (W_collect * W_la) ≥ 4 * (r - 1) := by
      have h₁₂₁ : 6 * (W_collect * W_la) ≥ r - 1 := h₁₁
      have h₁₂₂ : 24 * (W_collect * W_la) = 4 * (6 * (W_collect * W_la)) := by ring
      rw [h₁₂₂]
      have h₁₂₃ : 4 * (6 * (W_collect * W_la)) ≥ 4 * (r - 1) := by
        exact Nat.mul_le_mul_left 4 h₁₂₁
      exact h₁₂₃
    calc
      6 * W_tot ^ 2 ≥ 24 * (W_collect * W_la) := h₉
      _ ≥ 4 * (r - 1) := h₁₂

end H2

end ECDLP.R1018