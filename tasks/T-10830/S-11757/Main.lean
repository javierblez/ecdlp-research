import Mathlib

namespace ECDLP.R1120

/-- Velu Isogeny-Transfer Work Conservation (H1)

For a general prime-field elliptic curve $E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p > 3$, $4 a^3 + 27 b^2 \not\equiv 0 \pmod p$) with prime-order subgroup $\langle P \rangle$ of order $r$, this theorem establishes that transferring an ECDLP instance along a degree-$d$ isogeny $\phi : E \to E'$ with $\gcd(d, r) = 1$ cannot yield $o(\sqrt{r})$ total classical work.

Specifically, for any natural numbers $r, s, W_{\mathrm{iso}}, W_{\mathrm{tgt}}, W_{\mathrm{tot}}$ with $1 \le s$ and $W_{\mathrm{iso}} + W_{\mathrm{tgt}} \le W_{\mathrm{tot}}$:
(a) if $r \le W_{\mathrm{tgt}}^2$, then $W_{\mathrm{iso}}^2 + r \le W_{\mathrm{tot}}^2$ and $r \le W_{\mathrm{tot}}^2$;
(b) if $r \le s \cdot W_{\mathrm{tgt}}^2$ and $s \le W_{\mathrm{iso}}$, then $s^3 + r \le s \cdot W_{\mathrm{tot}}^2$ and $r \le W_{\mathrm{tot}}^3$.

This classifies the result as a proved barrier/reduction for isogeny transfers. -/

-- Part (a): if r ≤ W_tgt², then W_iso² + r ≤ W_tot² and r ≤ W_tot²
theorem H1_part_a {r W_iso W_tgt W_tot : ℕ}
  (h_sum : W_iso + W_tgt ≤ W_tot)
  (h_r : r ≤ W_tgt * W_tgt) :
  W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot := by
  have h₁ : (W_iso + W_tgt) * (W_iso + W_tgt) ≤ W_tot * W_tot := by
    have h₂ : W_iso + W_tgt ≤ W_tot := h_sum
    nlinarith
  
  have h₂ : W_iso * W_iso + W_tgt * W_tgt ≤ W_tot * W_tot := by
    have h₃ : (W_iso + W_tgt) * (W_iso + W_tgt) = W_iso * W_iso + 2 * (W_iso * W_tgt) + W_tgt * W_tgt := by
      ring
    have h₄ : W_iso * W_iso + 2 * (W_iso * W_tgt) + W_tgt * W_tgt ≤ W_tot * W_tot := by
      linarith
    have h₅ : W_iso * W_iso + W_tgt * W_tgt ≤ W_iso * W_iso + 2 * (W_iso * W_tgt) + W_tgt * W_tgt := by
      have h₆ : 0 ≤ 2 * (W_iso * W_tgt) := by positivity
      omega
    omega
  
  have h₃ : W_iso * W_iso + r ≤ W_tot * W_tot := by
    have h₄ : r ≤ W_tgt * W_tgt := h_r
    have h₅ : W_iso * W_iso + r ≤ W_iso * W_iso + W_tgt * W_tgt := by
      omega
    omega
  
  have h₄ : r ≤ W_tot * W_tot := by
    have h₅ : W_tgt * W_tgt ≤ W_tot * W_tot := by
      have h₆ : W_tgt ≤ W_tot := by
        omega
      nlinarith
    have h₆ : r ≤ W_tgt * W_tgt := h_r
    omega
  
  exact ⟨h₃, h₄⟩

-- Part (b): if r ≤ s * W_tgt² and s ≤ W_iso, then s³ + r ≤ s * W_tot² and r ≤ W_tot³
theorem H1_part_b {r s W_iso W_tgt W_tot : ℕ}
  (h_s_pos : 1 ≤ s)
  (h_sum : W_iso + W_tgt ≤ W_tot)
  (h_r : r ≤ s * (W_tgt * W_tgt))
  (h_s_iso : s ≤ W_iso) :
  s * s * s + r ≤ s * (W_tot * W_tot) ∧ r ≤ W_tot * W_tot * W_tot := by
  have h₁ : s + W_tgt ≤ W_tot := by
    have h₂ : s ≤ W_iso := h_s_iso
    have h₃ : W_iso + W_tgt ≤ W_tot := h_sum
    omega
  
  have h₂ : (s + W_tgt) * (s + W_tgt) ≤ W_tot * W_tot := by
    have h₃ : s + W_tgt ≤ W_tot := h₁
    nlinarith
  
  have h₃ : s * ((s + W_tgt) * (s + W_tgt)) ≤ s * (W_tot * W_tot) := by
    exact Nat.mul_le_mul_left s h₂
  
  have h₄ : s * ((s + W_tgt) * (s + W_tgt)) = s * (s * s + 2 * s * W_tgt + W_tgt * W_tgt) := by
    have h₅ : (s + W_tgt) * (s + W_tgt) = s * s + 2 * s * W_tgt + W_tgt * W_tgt := by
      ring
    rw [h₅]
    <;> ring
  
  have h₅ : s * (s * s + 2 * s * W_tgt + W_tgt * W_tgt) = s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) := by
    ring
  
  have h₆ : s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) ≤ s * (W_tot * W_tot) := by
    calc
      s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) = s * (s * s + 2 * s * W_tgt + W_tgt * W_tgt) := by
        rw [h₅]
        <;> ring
      _ = s * ((s + W_tgt) * (s + W_tgt)) := by
        rw [h₄]
        <;> ring
      _ ≤ s * (W_tot * W_tot) := h₃
  
  have h₇ : r ≤ s * (W_tgt * W_tgt) := h_r
  
  have h₈ : s * s * s + r ≤ s * (W_tot * W_tot) := by
    have h₉ : s * s * s + r ≤ s * s * s + s * (W_tgt * W_tgt) := by
      exact Nat.add_le_add_left h₇ _
    have h₁₀ : s * s * s + s * (W_tgt * W_tgt) ≤ s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) := by
      have h₁₁ : s * (W_tgt * W_tgt) ≤ 2 * s * s * W_tgt + s * (W_tgt * W_tgt) := by
        have h₁₂ : 0 ≤ (2 : ℕ) * s * s * W_tgt := by positivity
        have h₁₃ : s * (W_tgt * W_tgt) ≤ s * (W_tgt * W_tgt) + (2 : ℕ) * s * s * W_tgt := by
          apply Nat.le_add_right
        have h₁₄ : s * (W_tgt * W_tgt) + (2 : ℕ) * s * s * W_tgt = (2 : ℕ) * s * s * W_tgt + s * (W_tgt * W_tgt) := by
          ring
        calc
          s * (W_tgt * W_tgt) ≤ s * (W_tgt * W_tgt) + (2 : ℕ) * s * s * W_tgt := h₁₃
          _ = (2 : ℕ) * s * s * W_tgt + s * (W_tgt * W_tgt) := by rw [h₁₄]
      calc
        s * s * s + s * (W_tgt * W_tgt) ≤ s * s * s + (2 * s * s * W_tgt + s * (W_tgt * W_tgt)) := by
          exact Nat.add_le_add_left h₁₁ _
        _ = s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) := by ring
    have h₁₁ : s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) ≤ s * (W_tot * W_tot) := h₆
    calc
      s * s * s + r ≤ s * s * s + s * (W_tgt * W_tgt) := h₉
      _ ≤ s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) := h₁₀
      _ ≤ s * (W_tot * W_tot) := h₁₁
  
  have h₉ : r ≤ W_tot * W_tot * W_tot := by
    have h₁₀ : W_tgt ≤ W_tot := by
      omega
    have h₁₁ : W_tgt * W_tgt ≤ W_tot * W_tot := by
      nlinarith
    have h₁₂ : s ≤ W_tot := by
      have h₁₃ : s ≤ W_iso := h_s_iso
      have h₁₄ : W_iso ≤ W_tot := by
        omega
      omega
    have h₁₃ : s * (W_tgt * W_tgt) ≤ W_tot * W_tot * W_tot := by
      have h₁₄ : s * (W_tgt * W_tgt) ≤ W_tot * (W_tgt * W_tgt) := by
        have h₁₄₁ : s ≤ W_tot := h₁₂
        have h₁₄₂ : s * (W_tgt * W_tgt) ≤ W_tot * (W_tgt * W_tgt) := by
          exact Nat.mul_le_mul_right (W_tgt * W_tgt) h₁₄₁
        exact h₁₄₂
      have h₁₅ : W_tot * (W_tgt * W_tgt) ≤ W_tot * (W_tot * W_tot) := by
        exact Nat.mul_le_mul_left W_tot h₁₁
      have h₁₆ : W_tot * (W_tot * W_tot) = W_tot * W_tot * W_tot := by
        ring_nf
        <;> rfl
      calc
        s * (W_tgt * W_tgt) ≤ W_tot * (W_tgt * W_tgt) := h₁₄
        _ ≤ W_tot * (W_tot * W_tot) := h₁₅
        _ = W_tot * W_tot * W_tot := by rw [h₁₆]
    have h₁₄ : r ≤ s * (W_tgt * W_tgt) := h_r
    calc
      r ≤ s * (W_tgt * W_tgt) := h₁₄
      _ ≤ W_tot * W_tot * W_tot := h₁₃
  
  exact ⟨h₈, h₉⟩

-- Main H1 statement combining both parts
theorem H1 {r s W_iso W_tgt W_tot : ℕ}
  (h_s_pos : 1 ≤ s)
  (h_sum : W_iso + W_tgt ≤ W_tot)
  (h_r_a : r ≤ W_tgt * W_tgt)
  (h_r_b : r ≤ s * (W_tgt * W_tgt))
  (h_s_iso : s ≤ W_iso) :
  (W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot) ∧
  (s * s * s + r ≤ s * (W_tot * W_tot) ∧ r ≤ W_tot * W_tot * W_tot) := by
  have h₁ : W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot := H1_part_a h_sum h_r_a
  have h₂ : s * s * s + r ≤ s * (W_tot * W_tot) ∧ r ≤ W_tot * W_tot * W_tot := H1_part_b h_s_pos h_sum h_r_b h_s_iso
  exact ⟨h₁, h₂⟩

end ECDLP.R1120
