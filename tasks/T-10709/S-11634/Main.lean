import Mathlib.Tactic

universe u

/-!
# `ECDLP.R1117.H3`: Divisor-Arithmetic Cancellation (T-10709)

Formal Lean 4 proof of `ECDLP.R1117.H3` with zero `sorry` and zero custom axioms
(standard Mathlib axioms only).

Setting: a genus-`g` (`g ≥ 1`) cover Jacobian incurs Cantor/Mumford
divisor-arithmetic cost `C_g ≥ g` field operations per step, i.e.
`W_arith ≥ C_g * W_ops`.

(a) The generic step floor `W_ops² ≥ r` implies `W_arith² ≥ g²·r ≥ r`.

(b) Even a hypothetical genus-`g` step reduction `g·W_ops² ≥ r` cancels
    completely to `W_arith² ≥ g·r ≥ r`.

All variables range over `ℕ`. Every inequality is derived by `nlinarith` /
`linarith` from the hypotheses, multiplying only by variables (never by
compound terms), with `ring` used only for reassociation identities; no real
arithmetic is used.
-/

namespace ECDLP.R1117

/-- (a) Generic step floor cancellation:
      `W_ops² ≥ r` and `W_arith ≥ C_g * W_ops` with `C_g ≥ g ≥ 1`
      imply `W_arith² ≥ g²·r`. -/
theorem H3_partA {g Cg W_ops W_arith r : ℕ}
  (hg : 1 ≤ g) (hC : Cg ≥ g) (hW : W_arith ≥ Cg * W_ops)
  (hops : W_ops ^ 2 ≥ r) :
  W_arith ^ 2 ≥ g ^ 2 * r := by
  have h₁₁ : g * W_ops ≤ Cg * W_ops := by nlinarith [hC]
  have h₁ : W_arith ≥ g * W_ops := by linarith [hW, h₁₁]
  have h₂₁ : g ^ 2 * W_ops ≤ g * W_arith := by nlinarith [h₁]
  have h₂₂ : g ^ 2 * W_ops * W_ops ≤ g * W_arith * W_ops := by nlinarith [h₂₁]
  have h₂₃ : g * W_arith * W_ops ≤ W_arith * W_arith := by nlinarith [h₁]
  have h₂ : g ^ 2 * W_ops ^ 2 ≤ W_arith ^ 2 := by
    calc
      g ^ 2 * W_ops ^ 2 = g ^ 2 * W_ops * W_ops := by ring
      _ ≤ g * W_arith * W_ops := by linarith [h₂₂]
      _ ≤ W_arith * W_arith := by linarith [h₂₃]
      _ = W_arith ^ 2 := by ring
  have h₃₁ : g * r ≤ g * W_ops ^ 2 := by nlinarith [hops]
  have h₃₂ : g * (g * r) ≤ g * (g * W_ops ^ 2) := by nlinarith [h₃₁]
  have h₃₃ : g ^ 2 * r = g * (g * r) := by ring
  have h₃₄ : g ^ 2 * W_ops ^ 2 = g * (g * W_ops ^ 2) := by ring
  have h₃ : g ^ 2 * r ≤ g ^ 2 * W_ops ^ 2 := by linarith [h₃₂, h₃₃, h₃₄]
  calc
    W_arith ^ 2 ≥ g ^ 2 * W_ops ^ 2 := by exact h₂
    _ ≥ g ^ 2 * r := by exact h₃

/-- (b) Hypothetical genus-`g` step reduction cancellation:
      `g·W_ops² ≥ r` and `W_arith ≥ C_g * W_ops` with `C_g ≥ g ≥ 1`
      imply `W_arith² ≥ g·r`. -/
theorem H3_partB {g Cg W_ops W_arith r : ℕ}
  (hg : 1 ≤ g) (hC : Cg ≥ g) (hW : W_arith ≥ Cg * W_ops)
  (hred : g * W_ops ^ 2 ≥ r) :
  W_arith ^ 2 ≥ g * r := by
  have h₁₁ : g * W_ops ≤ Cg * W_ops := by nlinarith [hC]
  have h₁ : W_arith ≥ g * W_ops := by linarith [hW, h₁₁]
  have h₂₁ : g ^ 2 * W_ops ≤ g * W_arith := by nlinarith [h₁]
  have h₂₂ : g ^ 2 * W_ops * W_ops ≤ g * W_arith * W_ops := by nlinarith [h₂₁]
  have h₂₃ : g * W_arith * W_ops ≤ W_arith * W_arith := by nlinarith [h₁]
  have h₂ : g ^ 2 * W_ops ^ 2 ≤ W_arith ^ 2 := by
    calc
      g ^ 2 * W_ops ^ 2 = g ^ 2 * W_ops * W_ops := by ring
      _ ≤ g * W_arith * W_ops := by linarith [h₂₂]
      _ ≤ W_arith * W_arith := by linarith [h₂₃]
      _ = W_arith ^ 2 := by ring
  have h₃₁ : g * r ≤ g * (g * W_ops ^ 2) := by nlinarith [hred]
  have h₃₂ : g ^ 2 * W_ops ^ 2 = g * (g * W_ops ^ 2) := by ring
  have h₃ : g * r ≤ g ^ 2 * W_ops ^ 2 := by linarith [h₃₁, h₃₂]
  calc
    W_arith ^ 2 ≥ g ^ 2 * W_ops ^ 2 := by exact h₂
    _ ≥ g * r := by exact h₃

/-- `ECDLP.R1117.H3`: divisor-arithmetic cancellation. Both parts:
  (a) `W_ops² ≥ r` ⟹ `W_arith² ≥ g²·r ≥ r`,
  (b) `g·W_ops² ≥ r` ⟹ `W_arith² ≥ g·r ≥ r`. -/
theorem H3 {g Cg W_ops W_arith r : ℕ}
  (hg : 1 ≤ g) (hC : Cg ≥ g) (hW : W_arith ≥ Cg * W_ops) :
  (∀ (hops : W_ops ^ 2 ≥ r), W_arith ^ 2 ≥ g ^ 2 * r ∧ g ^ 2 * r ≥ r) ∧
  (∀ (hred : g * W_ops ^ 2 ≥ r), W_arith ^ 2 ≥ g * r ∧ g * r ≥ r) := by
  have h_partA : ∀ (hops : W_ops ^ 2 ≥ r), W_arith ^ 2 ≥ g ^ 2 * r ∧ g ^ 2 * r ≥ r := by
    intro hops
    have h₁ : W_arith ^ 2 ≥ g ^ 2 * r := H3_partA hg hC hW hops
    have hg₂ : g ≤ g * g := by nlinarith [hg]
    have hg₃ : 1 ≤ g * g := by linarith [hg, hg₂]
    have h₂ : g ^ 2 * r ≥ r := by nlinarith [hg₃]
    exact ⟨h₁, h₂⟩
  have h_partB : ∀ (hred : g * W_ops ^ 2 ≥ r), W_arith ^ 2 ≥ g * r ∧ g * r ≥ r := by
    intro hred
    have h₁ : W_arith ^ 2 ≥ g * r := H3_partB hg hC hW hred
    have h₂ : g * r ≥ r := by nlinarith [hg]
    exact ⟨h₁, h₂⟩
  exact ⟨h_partA, h_partB⟩

/-- `ECDLP.R1117.main`: the divisor-arithmetic cancellation theorem,
  restated as the top-level alias for this reduction step. -/
theorem main {g Cg W_ops W_arith r : ℕ}
  (hg : 1 ≤ g) (hC : Cg ≥ g) (hW : W_arith ≥ Cg * W_ops) :
  (∀ (hops : W_ops ^ 2 ≥ r), W_arith ^ 2 ≥ g ^ 2 * r ∧ g ^ 2 * r ≥ r) ∧
  (∀ (hred : g * W_ops ^ 2 ≥ r), W_arith ^ 2 ≥ g * r ∧ g * r ≥ r) := by
  exact H3 hg hC hW

end ECDLP.R1117
