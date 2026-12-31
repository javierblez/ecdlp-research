import Mathlib

namespace ECDLP.R1018

/-- H2: $G_6$-Quotient $m = 2$ Index-Calculus Work Conservation
For prime-order $j = 0$ CM curves $E_b / \mathbb{F}_p : y^2 = x^3 + b$ with $G_6$-quotient factor base of $F$ non-identity orbits,
per-relation search work $W_{\mathrm{rel}}$ satisfying $6 F^2 W_{\mathrm{rel}} \ge r - 1$,
relation-collection work $W_{\mathrm{collect}} \ge F W_{\mathrm{rel}}$,
linear-algebra work $W_{\mathrm{la}} \ge F$,
and total work $W_{\mathrm{tot}} \ge W_{\mathrm{collect}} + W_{\mathrm{la}}$.
Proves $6 F W_{\mathrm{collect}} \ge r - 1$, $6 W_{\mathrm{collect}} W_{\mathrm{la}} \ge r - 1$,
and $6 W_{\mathrm{tot}}^2 \ge 4(r - 1)$, showing factor-base balancing cannot beat $\Omega(\sqrt{r})$ against the calibrated $\sqrt{6}$ order-$6$ Pollard-rho baseline. -/

theorem H2_ineq_one {F W_rel W_collect r : ℕ}
  (h₁ : 6 * F * F * W_rel ≥ r - 1)
  (h₂ : W_collect ≥ F * W_rel) :
  6 * F * W_collect ≥ r - 1 := by
  have h₃ : 6 * F * W_collect ≥ 6 * F * (F * W_rel) := by
    have h₄ : W_collect ≥ F * W_rel := h₂
    have h₅ : 6 * F * W_collect ≥ 6 * F * (F * W_rel) := by
      have h₆ : 6 * F ≥ 0 := by positivity
      nlinarith
    exact h₅
  have h₄ : 6 * F * (F * W_rel) = 6 * F * F * W_rel := by ring
  have h₅ : 6 * F * (F * W_rel) ≥ r - 1 := by
    calc
      6 * F * (F * W_rel) = 6 * F * F * W_rel := by ring
      _ ≥ r - 1 := h₁
  have h₆ : 6 * F * W_collect ≥ r - 1 := by
    calc
      6 * F * W_collect ≥ 6 * F * (F * W_rel) := h₃
      _ ≥ r - 1 := h₅
  exact h₆

theorem H2_ineq_two {F W_rel W_collect W_la r : ℕ}
  (h₁ : 6 * F * F * W_rel ≥ r - 1)
  (h₂ : W_collect ≥ F * W_rel)
  (h₃ : W_la ≥ F) :
  6 * W_collect * W_la ≥ r - 1 := by
  have h₄ : W_collect * W_la ≥ (F * W_rel) * F := by
    have h₅ : W_collect ≥ F * W_rel := h₂
    have h₆ : W_la ≥ F := h₃
    have h₇ : W_collect * W_la ≥ (F * W_rel) * F := by
      calc
        W_collect * W_la ≥ (F * W_rel) * W_la := by
          exact Nat.mul_le_mul_right W_la h₅
        _ ≥ (F * W_rel) * F := by
          exact Nat.mul_le_mul_left (F * W_rel) h₆
    exact h₇
  have h₅ : (F * W_rel) * F = F * F * W_rel := by ring
  have h₆ : W_collect * W_la ≥ F * F * W_rel := by
    calc
      W_collect * W_la ≥ (F * W_rel) * F := h₄
      _ = F * F * W_rel := by ring
  have h₇ : 6 * W_collect * W_la ≥ 6 * (F * F * W_rel) := by
    have h₈ : 6 * W_collect * W_la = 6 * (W_collect * W_la) := by ring
    have h₉ : 6 * (F * F * W_rel) = 6 * (F * F * W_rel) := rfl
    have h₁₀ : W_collect * W_la ≥ F * F * W_rel := h₆
    have h₁₁ : 6 * (W_collect * W_la) ≥ 6 * (F * F * W_rel) := by
      exact Nat.mul_le_mul_left 6 h₁₀
    calc
      6 * W_collect * W_la = 6 * (W_collect * W_la) := by ring
      _ ≥ 6 * (F * F * W_rel) := h₁₁
      _ = 6 * (F * F * W_rel) := by rfl
  have h₈ : 6 * (F * F * W_rel) = 6 * F * F * W_rel := by ring
  have h₉ : 6 * W_collect * W_la ≥ 6 * F * F * W_rel := by
    calc
      6 * W_collect * W_la ≥ 6 * (F * F * W_rel) := h₇
      _ = 6 * F * F * W_rel := by ring
  have h₁₀ : 6 * F * F * W_rel ≥ r - 1 := h₁
  have h₁₁ : 6 * W_collect * W_la ≥ r - 1 := by
    calc
      6 * W_collect * W_la ≥ 6 * F * F * W_rel := h₉
      _ ≥ r - 1 := h₁₀
  exact h₁₁

theorem H2_ineq_three {W_collect W_la W_tot r : ℕ}
  (h₁ : 6 * W_collect * W_la ≥ r - 1)
  (h₂ : W_tot ≥ W_collect + W_la) :
  6 * W_tot * W_tot ≥ 4 * (r - 1) := by
  have h₃ : W_tot * W_tot ≥ (W_collect + W_la) * (W_collect + W_la) := by
    have h₄ : W_tot ≥ W_collect + W_la := h₂
    nlinarith
  have h₄ : (W_collect + W_la) * (W_collect + W_la) ≥ 4 * (W_collect * W_la) := by
    have h₅ : (W_collect + W_la) * (W_collect + W_la) = W_collect * W_collect + 2 * (W_collect * W_la) + W_la * W_la := by
      ring
    rw [h₅]
    have h₆ : W_collect * W_collect + W_la * W_la ≥ 2 * (W_collect * W_la) := by
      cases' le_total W_collect W_la with h h <;>
        nlinarith [mul_self_nonneg (W_collect - W_la), mul_self_nonneg (W_la - W_collect)]
    nlinarith
  have h₅ : W_tot * W_tot ≥ 4 * (W_collect * W_la) := by
    calc
      W_tot * W_tot ≥ (W_collect + W_la) * (W_collect + W_la) := h₃
      _ ≥ 4 * (W_collect * W_la) := h₄
  have h₆ : 6 * W_tot * W_tot ≥ 6 * (4 * (W_collect * W_la)) := by
    have h₇ : 6 * W_tot * W_tot = 6 * (W_tot * W_tot) := by ring
    have h₈ : 6 * (4 * (W_collect * W_la)) = 6 * (4 * (W_collect * W_la)) := rfl
    have h₉ : W_tot * W_tot ≥ 4 * (W_collect * W_la) := h₅
    have h₁₀ : 6 * (W_tot * W_tot) ≥ 6 * (4 * (W_collect * W_la)) := by
      exact Nat.mul_le_mul_left 6 h₉
    calc
      6 * W_tot * W_tot = 6 * (W_tot * W_tot) := by ring
      _ ≥ 6 * (4 * (W_collect * W_la)) := h₁₀
      _ = 6 * (4 * (W_collect * W_la)) := by rfl
  have h₇ : 6 * (4 * (W_collect * W_la)) = 24 * (W_collect * W_la) := by ring
  have h₈ : 6 * W_tot * W_tot ≥ 24 * (W_collect * W_la) := by
    calc
      6 * W_tot * W_tot ≥ 6 * (4 * (W_collect * W_la)) := h₆
      _ = 24 * (W_collect * W_la) := by ring
  have h₉ : 6 * W_collect * W_la ≥ r - 1 := h₁
  have h₁₀ : 24 * (W_collect * W_la) = 4 * (6 * W_collect * W_la) := by ring
  have h₁₁ : 4 * (6 * W_collect * W_la) ≥ 4 * (r - 1) := by
    have h₁₂ : 6 * W_collect * W_la ≥ r - 1 := h₉
    have h₁₃ : 4 * (6 * W_collect * W_la) ≥ 4 * (r - 1) := by
      exact Nat.mul_le_mul_left 4 h₁₂
    exact h₁₃
  have h₁₂ : 6 * W_tot * W_tot ≥ 4 * (r - 1) := by
    calc
      6 * W_tot * W_tot ≥ 24 * (W_collect * W_la) := h₈
      _ = 4 * (6 * W_collect * W_la) := by ring
      _ ≥ 4 * (r - 1) := h₁₁
  exact h₁₂

end ECDLP.R1018