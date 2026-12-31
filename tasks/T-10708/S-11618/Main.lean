import Mathlib

open Nat

/-!
# ECDLP.R1117.H2: Cover-Genus Index-Calculus Balance Conservation

For genus-$g$ ($g \ge 1$) cover Jacobians $J_C(\mathbb{F}_p)$ carrying a prime-order subgroup
of order $r$ from $E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p > 3$, $4 a^3 + 27 b^2 \not\equiv 0 \pmod p$).

Under Gaudry-style relation-yield conservation $W_{\mathrm{rel}} F^2 \ge g r$ and sparse
linear-algebra work $W_{\mathrm{LA}} \ge F^2$, prove via AM-GM conservation that total
index-calculus work $W_{\mathrm{IC}} = W_{\mathrm{rel}} + W_{\mathrm{LA}}$ satisfies
$W_{\mathrm{IC}}^2 \ge 4 g r \ge 4 r$.

This shows the tradeoff between factor-base size $F$ and genus $g$, and why balancing
$W_{\mathrm{rel}}$ and $W_{\mathrm{LA}}$ cannot beat $\Omega(\sqrt{r})$ total work on
prime-field covers.
-/

namespace ECDLP.R1117

section H2

/-- AM-GM inequality for natural numbers: $(a + b)^2 \ge 4ab$. -/
lemma amgm_sq (a b : ℕ) : (a + b) ^ 2 ≥ 4 * a * b := by
  have h₁ : (a + b) ^ 2 ≥ 4 * a * b := by
    cases' le_total a b with h h
    · -- Case: a ≤ b
      have h₂ : a ≤ b := h
      have h₃ : (a + b) ^ 2 ≥ 4 * a * b := by
        have h₄ : b = a + (b - a) := by
          have h₅ : a ≤ b := h₂
          have h₆ : a + (b - a) = b := by
            rw [Nat.add_comm]
            <;> rw [Nat.sub_add_cancel h₅]
          omega
        have h₅ : (a + b) ^ 2 = (a + (a + (b - a))) ^ 2 := by
          rw [h₄]
          <;> simp [add_assoc]
          <;> ring_nf
        rw [h₅]
        have h₆ : (a + (a + (b - a))) ^ 2 ≥ 4 * a * (a + (b - a)) := by
          have h₇ : (a + (a + (b - a))) ^ 2 = (2 * a + (b - a)) ^ 2 := by
            ring_nf
            <;> simp [add_assoc, add_comm, add_left_comm]
            <;> ring_nf
          rw [h₇]
          have h₈ : (2 * a + (b - a)) ^ 2 ≥ 4 * a * (a + (b - a)) := by
            have h₉ : (2 * a + (b - a)) ^ 2 = 4 * a * (a + (b - a)) + (b - a) ^ 2 := by
              have h₁₀ : (2 * a + (b - a)) ^ 2 = (2 * a) ^ 2 + 2 * (2 * a) * (b - a) + (b - a) ^ 2 := by
                ring_nf
                <;> simp [Nat.pow_two, Nat.mul_add, Nat.add_mul]
                <;> ring_nf
              have h₁₁ : 4 * a * (a + (b - a)) = 4 * a * a + 4 * a * (b - a) := by
                ring_nf
                <;> simp [Nat.mul_add, Nat.add_mul]
                <;> ring_nf
              have h₁₂ : (2 * a) ^ 2 + 2 * (2 * a) * (b - a) = 4 * a * a + 4 * a * (b - a) := by
                ring_nf
                <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                <;> ring_nf
              calc
                (2 * a + (b - a)) ^ 2 = (2 * a) ^ 2 + 2 * (2 * a) * (b - a) + (b - a) ^ 2 := by rw [h₁₀]
                _ = (4 * a * a + 4 * a * (b - a)) + (b - a) ^ 2 := by
                  rw [h₁₂]
                  <;> ring_nf
                _ = 4 * a * (a + (b - a)) + (b - a) ^ 2 := by
                  rw [h₁₁]
                  <;> ring_nf
            have h₁₀ : 4 * a * (a + (b - a)) + (b - a) ^ 2 ≥ 4 * a * (a + (b - a)) := by
              have h₁₁ : (b - a) ^ 2 ≥ 0 := by positivity
              omega
            linarith
          exact h₈
        have h₇ : 4 * a * (a + (b - a)) = 4 * a * b := by
          have h₈ : a + (b - a) = b := by
            have h₉ : a ≤ b := h₂
            rw [Nat.add_comm]
            <;> rw [Nat.sub_add_cancel h₉]
          rw [h₈]
          <;> ring
        have h₈ : (a + (a + (b - a))) ^ 2 ≥ 4 * a * b := by
          calc
            (a + (a + (b - a))) ^ 2 ≥ 4 * a * (a + (b - a)) := h₆
            _ = 4 * a * b := by rw [h₇]
        exact h₈
      exact h₃
    · -- Case: b ≤ a
      have h₂ : b ≤ a := h
      have h₃ : (a + b) ^ 2 ≥ 4 * a * b := by
        have h₄ : a = b + (a - b) := by
          have h₅ : b ≤ a := h₂
          have h₆ : b + (a - b) = a := by
            rw [Nat.add_comm]
            <;> rw [Nat.sub_add_cancel h₅]
          omega
        have h₅ : (a + b) ^ 2 = ((b + (a - b)) + b) ^ 2 := by
          rw [h₄]
          <;> simp [add_assoc]
          <;> ring_nf
        rw [h₅]
        have h₆ : ((b + (a - b)) + b) ^ 2 ≥ 4 * b * (b + (a - b)) := by
          have h₇ : ((b + (a - b)) + b) ^ 2 = (2 * b + (a - b)) ^ 2 := by
            ring_nf
            <;> simp [add_assoc, add_comm, add_left_comm]
            <;> ring_nf
          rw [h₇]
          have h₈ : (2 * b + (a - b)) ^ 2 ≥ 4 * b * (b + (a - b)) := by
            have h₉ : (2 * b + (a - b)) ^ 2 = 4 * b * (b + (a - b)) + (a - b) ^ 2 := by
              have h₁₀ : (2 * b + (a - b)) ^ 2 = (2 * b) ^ 2 + 2 * (2 * b) * (a - b) + (a - b) ^ 2 := by
                ring_nf
                <;> simp [Nat.pow_two, Nat.mul_add, Nat.add_mul]
                <;> ring_nf
              have h₁₁ : 4 * b * (b + (a - b)) = 4 * b * b + 4 * b * (a - b) := by
                ring_nf
                <;> simp [Nat.mul_add, Nat.add_mul]
                <;> ring_nf
              have h₁₂ : (2 * b) ^ 2 + 2 * (2 * b) * (a - b) = 4 * b * b + 4 * b * (a - b) := by
                ring_nf
                <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                <;> ring_nf
              calc
                (2 * b + (a - b)) ^ 2 = (2 * b) ^ 2 + 2 * (2 * b) * (a - b) + (a - b) ^ 2 := by rw [h₁₀]
                _ = (4 * b * b + 4 * b * (a - b)) + (a - b) ^ 2 := by
                  rw [h₁₂]
                  <;> ring_nf
                _ = 4 * b * (b + (a - b)) + (a - b) ^ 2 := by
                  rw [h₁₁]
                  <;> ring_nf
            have h₁₀ : 4 * b * (b + (a - b)) + (a - b) ^ 2 ≥ 4 * b * (b + (a - b)) := by
              have h₁₁ : (a - b) ^ 2 ≥ 0 := by positivity
              omega
            linarith
          exact h₈
        have h₇ : 4 * b * (b + (a - b)) = 4 * a * b := by
          have h₈ : b + (a - b) = a := by
            have h₉ : b ≤ a := h₂
            rw [Nat.add_comm]
            <;> rw [Nat.sub_add_cancel h₉]
          have h₉ : 4 * b * (b + (a - b)) = 4 * b * a := by rw [h₈]
          have h₁₀ : 4 * b * a = 4 * a * b := by ring
          linarith
        have h₈ : ((b + (a - b)) + b) ^ 2 ≥ 4 * a * b := by
          calc
            ((b + (a - b)) + b) ^ 2 ≥ 4 * b * (b + (a - b)) := h₆
            _ = 4 * a * b := by rw [h₇]
        exact h₈
      exact h₃
  exact h₁

/-- Core balance conservation: from $W_{\mathrm{rel}} \cdot F^2 \ge g \cdot r$ and $W_{\mathrm{LA}} \ge F^2$,
deduce $(W_{\mathrm{rel}} + W_{\mathrm{LA}})^2 \ge 4 \cdot g \cdot r$. -/
theorem H2_core (W_rel W_LA F g r : ℕ)
    (hg : 1 ≤ g)
    (h_rel : W_rel * (F * F) ≥ g * r)
    (h_la : W_LA ≥ F * F) :
    (W_rel + W_LA) ^ 2 ≥ 4 * g * r := by
  have h₁ : (W_rel + W_LA) ^ 2 ≥ 4 * W_rel * W_LA := by
    have h₁₁ : (W_rel + W_LA) ^ 2 ≥ 4 * W_rel * W_LA := by
      -- Apply AM-GM: (a + b)^2 ≥ 4ab
      have h₁₂ : (W_rel + W_LA) ^ 2 ≥ 4 * W_rel * W_LA := amgm_sq W_rel W_LA
      -- Simplify 4 * W_rel * W_LA to match the form
      simpa [mul_assoc, mul_comm, mul_left_comm] using h₁₂
    exact h₁₁
  
  have h₂ : 4 * W_rel * W_LA ≥ 4 * (W_rel * (F * F)) := by
    have h₂₁ : W_LA ≥ F * F := h_la
    have h₂₄ : W_rel * W_LA ≥ W_rel * (F * F) := by
      -- Since W_LA ≥ F^2, multiplying both sides by W_rel preserves the inequality
      exact Nat.mul_le_mul_left W_rel h₂₁
    have h₂₅ : 4 * (W_rel * W_LA) ≥ 4 * (W_rel * (F * F)) := by
      exact Nat.mul_le_mul_left 4 h₂₄
    calc
      4 * W_rel * W_LA = 4 * (W_rel * W_LA) := by ring
      _ ≥ 4 * (W_rel * (F * F)) := h₂₅
  
  have h₃ : 4 * (W_rel * (F * F)) ≥ 4 * (g * r) := by
    have h₃₁ : W_rel * (F * F) ≥ g * r := h_rel
    have h₃₂ : 4 * (W_rel * (F * F)) ≥ 4 * (g * r) := by
      exact Nat.mul_le_mul_left 4 h₃₁
    exact h₃₂
  
  have h₄ : (W_rel + W_LA) ^ 2 ≥ 4 * g * r := by
    calc
      (W_rel + W_LA) ^ 2 ≥ 4 * W_rel * W_LA := h₁
      _ ≥ 4 * (W_rel * (F * F)) := h₂
      _ ≥ 4 * (g * r) := h₃
      _ = 4 * g * r := by ring
  
  exact h₄

/-- Genus lower bound: from $(W_{\mathrm{rel}} + W_{\mathrm{LA}})^2 \ge 4 \cdot g \cdot r$ and $g \ge 1$,
deduce $(W_{\mathrm{rel}} + W_{\mathrm{LA}})^2 \ge 4 \cdot r$. -/
theorem H2_genus_bound (W_rel W_LA F g r : ℕ)
    (hg : 1 ≤ g)
    (h_core : (W_rel + W_LA) ^ 2 ≥ 4 * g * r) :
    (W_rel + W_LA) ^ 2 ≥ 4 * r := by
  have h₁ : 4 * g * r ≥ 4 * r := by
    have h₂ : g * r ≥ r := by
      have h₃ : g ≥ 1 := hg
      have h₄ : g * r ≥ 1 * r := by
        exact Nat.mul_le_mul_right r h₃
      have h₅ : 1 * r = r := by ring
      linarith
    have h₃ : 4 * g * r = 4 * (g * r) := by ring
    have h₄ : 4 * r = 4 * r := by rfl
    have h₅ : 4 * (g * r) ≥ 4 * r := by
      exact Nat.mul_le_mul_left 4 h₂
    linarith
  
  calc
    (W_rel + W_LA) ^ 2 ≥ 4 * g * r := h_core
    _ ≥ 4 * r := h₁

/-- Combined statement: under the index-calculus hypotheses, the total work satisfies
$W_{\mathrm{IC}}^2 \ge 4 g r \ge 4 r$. -/
theorem H2 (W_rel W_LA F g r : ℕ)
    (hg : 1 ≤ g)
    (h_rel : W_rel * (F * F) ≥ g * r)
    (h_la : W_LA ≥ F * F) :
    (W_rel + W_LA) ^ 2 ≥ 4 * g * r ∧ (W_rel + W_LA) ^ 2 ≥ 4 * r := by
  have h_core : (W_rel + W_LA) ^ 2 ≥ 4 * g * r := H2_core W_rel W_LA F g r hg h_rel h_la
  have h_genus : (W_rel + W_LA) ^ 2 ≥ 4 * r := H2_genus_bound W_rel W_LA F g r hg h_core
  exact ⟨h_core, h_genus⟩

/-- Compatibility alias for H2 -/
theorem ECDLP_R1117_H2 (W_rel W_LA F g r : ℕ)
    (hg : 1 ≤ g)
    (h_rel : W_rel * (F * F) ≥ g * r)
    (h_la : W_LA ≥ F * F) :
    (W_rel + W_LA) ^ 2 ≥ 4 * g * r ∧ (W_rel + W_LA) ^ 2 ≥ 4 * r := H2 W_rel W_LA F g r hg h_rel h_la

end H2

end ECDLP.R1117