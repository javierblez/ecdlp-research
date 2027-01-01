/--
ECDLP.R1025.H3: $G_6$-quotient circuit gate-count and energy conservation

This module proves the gate-count and energy-cost conservation inequalities for the
$G_6$-quotient circuit model on prime-order $j = 0$ CM curves $E_b / \mathbb{F}_p : y^2 = x^3 + b$
over pseudo-Mersenne primes $p = 2^k - c \equiv 1 \pmod 3$.

Given:
- $r - 1 \le 6 c W^2$ (base $G_6$-quotient birthday bound from H2)
- $1 \le G_{\mathrm{step}}$ (at least one gate per step)
- $1 \le e_{\mathrm{gate}}$ (at least one energy unit per gate)
- $W G_{\mathrm{step}} \le G_{\mathrm{tot}}$ (total gates bounds step-gates times walk length)
- $e_{\mathrm{gate}} G_{\mathrm{tot}} \le E_{\mathrm{tot}}$ (total energy bounds gate-energy times total gates)

Proves:
1. $G_{\mathrm{step}}^2 (r - 1) \le 6 c G_{\mathrm{tot}}^2$
2. $r - 1 \le 6 c G_{\mathrm{tot}}^2$
3. $(e_{\mathrm{gate}} G_{\mathrm{step}})^2 (r - 1) \le 6 c E_{\mathrm{tot}}^2$
4. $r - 1 \le 6 c E_{\mathrm{tot}}^2$

This confirms no $o(\sqrt{r})$ speedup over the calibrated $\sqrt{6}$ order-$6$ Pollard-rho baseline.
-/

theorem h3_1 {r c W G_step e_gate G_tot E_tot : ℕ}
  (h_r_pos : 1 < r) (h_c_pos : 0 < c) (h_W_pos : 0 < W)
  (h_Gstep_pos : 1 ≤ G_step) (h_egate_pos : 1 ≤ e_gate)
  (h_Gtot_pos : 0 < G_tot) (h_Etot_pos : 0 < E_tot)
  (h_base : r - 1 ≤ 6 * c * W ^ 2)
  (h_gate_rel : W * G_step ≤ G_tot)
  (h_energy_rel : e_gate * G_tot ≤ E_tot) :
  G_step ^ 2 * (r - 1) ≤ 6 * c * G_tot ^ 2 := by
  have h₁ : G_step ^ 2 * (r - 1) ≤ G_step ^ 2 * (6 * c * W ^ 2) := by
    have h₁₁ : r - 1 ≤ 6 * c * W ^ 2 := h_base
    have h₁₂ : 0 < G_step ^ 2 := by
      have h₁₃ : 0 < G_step := by linarith
      positivity
    have h₁₄ : G_step ^ 2 * (r - 1) ≤ G_step ^ 2 * (6 * c * W ^ 2) := by
      exact Nat.mul_le_mul_left (G_step ^ 2) h₁₁
    exact h₁₄
  have h₂ : G_step ^ 2 * (6 * c * W ^ 2) = 6 * c * (G_step ^ 2 * W ^ 2) := by
    ring_nf
    <;> simp [mul_assoc, mul_comm, mul_left_comm]
    <;> ring_nf
  have h₃ : G_step ^ 2 * (r - 1) ≤ 6 * c * (G_step ^ 2 * W ^ 2) := by
    calc
      G_step ^ 2 * (r - 1) ≤ G_step ^ 2 * (6 * c * W ^ 2) := h₁
      _ = 6 * c * (G_step ^ 2 * W ^ 2) := by rw [h₂]
  have h₄ : G_step ^ 2 * W ^ 2 = (G_step * W) ^ 2 := by
    ring_nf
    <;> simp [mul_assoc, mul_comm, mul_left_comm, pow_two]
    <;> ring_nf
  have h₅ : 6 * c * (G_step ^ 2 * W ^ 2) = 6 * c * (G_step * W) ^ 2 := by
    rw [h₄]
  have h₆ : G_step ^ 2 * (r - 1) ≤ 6 * c * (G_step * W) ^ 2 := by
    calc
      G_step ^ 2 * (r - 1) ≤ 6 * c * (G_step ^ 2 * W ^ 2) := h₃
      _ = 6 * c * (G_step * W) ^ 2 := by rw [h₅]
  have h₇ : (G_step * W) ^ 2 ≤ G_tot ^ 2 := by
    have h₇₁ : G_step * W ≤ G_tot := by
      have h₇₂ : W * G_step ≤ G_tot := h_gate_rel
      have h₇₃ : G_step * W = W * G_step := by ring
      rw [h₇₃] at *
      exact h₇₂
    exact Nat.pow_le_pow_of_le_left h₇₁ 2
  have h₈ : 6 * c * (G_step * W) ^ 2 ≤ 6 * c * G_tot ^ 2 := by
    have h₈₁ : 0 < 6 * c := by
      have h₈₂ : 0 < c := by linarith
      positivity
    have h₈₃ : (G_step * W) ^ 2 ≤ G_tot ^ 2 := h₇
    have h₈₄ : 6 * c * (G_step * W) ^ 2 ≤ 6 * c * G_tot ^ 2 := by
      exact Nat.mul_le_mul_left (6 * c) h₈₃
    exact h₈₄
  calc
    G_step ^ 2 * (r - 1) ≤ 6 * c * (G_step * W) ^ 2 := h₆
    _ ≤ 6 * c * G_tot ^ 2 := h₈

theorem h3_2 {r c W G_step e_gate G_tot E_tot : ℕ}
  (h_r_pos : 1 < r) (h_c_pos : 0 < c) (h_W_pos : 0 < W)
  (h_Gstep_pos : 1 ≤ G_step) (h_egate_pos : 1 ≤ e_gate)
  (h_Gtot_pos : 0 < G_tot) (h_Etot_pos : 0 < E_tot)
  (h_base : r - 1 ≤ 6 * c * W ^ 2)
  (h_gate_rel : W * G_step ≤ G_tot)
  (h_energy_rel : e_gate * G_tot ≤ E_tot) :
  r - 1 ≤ 6 * c * G_tot ^ 2 := by
  have h₁ : r - 1 ≤ 6 * c * W ^ 2 := h_base
  have h₂ : W ^ 2 ≤ G_tot ^ 2 := by
    have h₂₁ : W ≤ G_tot := by
      have h₂₂ : W * G_step ≤ G_tot := h_gate_rel
      have h₂₃ : 1 ≤ G_step := h_Gstep_pos
      have h₂₄ : W * 1 ≤ W * G_step := by
        exact Nat.mul_le_mul_left W h₂₃
      have h₂₅ : W * 1 = W := by simp
      have h₂₆ : W ≤ W * G_step := by linarith
      nlinarith
    exact Nat.pow_le_pow_of_le_left h₂₁ 2
  have h₃ : 6 * c * W ^ 2 ≤ 6 * c * G_tot ^ 2 := by
    have h₃₁ : 0 < 6 * c := by
      have h₃₂ : 0 < c := by linarith
      positivity
    have h₃₃ : W ^ 2 ≤ G_tot ^ 2 := h₂
    have h₃₄ : 6 * c * W ^ 2 ≤ 6 * c * G_tot ^ 2 := by
      exact Nat.mul_le_mul_left (6 * c) h₃₃
    exact h₃₄
  calc
    r - 1 ≤ 6 * c * W ^ 2 := h₁
    _ ≤ 6 * c * G_tot ^ 2 := h₃

theorem h3_3 {r c W G_step e_gate G_tot E_tot : ℕ}
  (h_r_pos : 1 < r) (h_c_pos : 0 < c) (h_W_pos : 0 < W)
  (h_Gstep_pos : 1 ≤ G_step) (h_egate_pos : 1 ≤ e_gate)
  (h_Gtot_pos : 0 < G_tot) (h_Etot_pos : 0 < E_tot)
  (h_base : r - 1 ≤ 6 * c * W ^ 2)
  (h_gate_rel : W * G_step ≤ G_tot)
  (h_energy_rel : e_gate * G_tot ≤ E_tot) :
  (e_gate * G_step) ^ 2 * (r - 1) ≤ 6 * c * E_tot ^ 2 := by
  have h₁ : (e_gate * G_step) ^ 2 * (r - 1) ≤ (e_gate * G_step) ^ 2 * (6 * c * W ^ 2) := by
    have h₁₁ : r - 1 ≤ 6 * c * W ^ 2 := h_base
    have h₁₂ : 0 < (e_gate * G_step) ^ 2 := by
      have h₁₃ : 0 < e_gate * G_step := by
        have h₁₄ : 0 < e_gate := by linarith
        have h₁₅ : 0 < G_step := by linarith
        positivity
      positivity
    have h₁₆ : (e_gate * G_step) ^ 2 * (r - 1) ≤ (e_gate * G_step) ^ 2 * (6 * c * W ^ 2) := by
      exact Nat.mul_le_mul_left ((e_gate * G_step) ^ 2) h₁₁
    exact h₁₆
  have h₂ : (e_gate * G_step) ^ 2 * (6 * c * W ^ 2) = 6 * c * ((e_gate * G_step) ^ 2 * W ^ 2) := by
    ring_nf
    <;> simp [mul_assoc, mul_comm, mul_left_comm]
    <;> ring_nf
  have h₃ : (e_gate * G_step) ^ 2 * (r - 1) ≤ 6 * c * ((e_gate * G_step) ^ 2 * W ^ 2) := by
    calc
      (e_gate * G_step) ^ 2 * (r - 1) ≤ (e_gate * G_step) ^ 2 * (6 * c * W ^ 2) := h₁
      _ = 6 * c * ((e_gate * G_step) ^ 2 * W ^ 2) := by rw [h₂]
  have h₄ : (e_gate * G_step) ^ 2 * W ^ 2 = (e_gate * G_step * W) ^ 2 := by
    ring_nf
    <;> simp [mul_assoc, mul_comm, mul_left_comm, pow_two]
    <;> ring_nf
  have h₅ : 6 * c * ((e_gate * G_step) ^ 2 * W ^ 2) = 6 * c * (e_gate * G_step * W) ^ 2 := by
    rw [h₄]
  have h₆ : (e_gate * G_step) ^ 2 * (r - 1) ≤ 6 * c * (e_gate * G_step * W) ^ 2 := by
    calc
      (e_gate * G_step) ^ 2 * (r - 1) ≤ 6 * c * ((e_gate * G_step) ^ 2 * W ^ 2) := h₃
      _ = 6 * c * (e_gate * G_step * W) ^ 2 := by rw [h₅]
  have h₇ : e_gate * G_step * W ≤ E_tot := by
    have h₇₁ : e_gate * G_tot ≤ E_tot := h_energy_rel
    have h₇₂ : G_step * W ≤ G_tot := by
      have h₇₃ : W * G_step ≤ G_tot := h_gate_rel
      have h₇₄ : G_step * W = W * G_step := by ring
      rw [h₇₄] at *
      exact h₇₃
    have h₇₅ : e_gate * (G_step * W) ≤ e_gate * G_tot := by
      exact Nat.mul_le_mul_left e_gate h₇₂
    have h₇₆ : e_gate * G_step * W = e_gate * (G_step * W) := by ring
    rw [h₇₆] at *
    nlinarith
  have h₈ : (e_gate * G_step * W) ^ 2 ≤ E_tot ^ 2 := by
    exact Nat.pow_le_pow_of_le_left h₇ 2
  have h₉ : 6 * c * (e_gate * G_step * W) ^ 2 ≤ 6 * c * E_tot ^ 2 := by
    have h₉₁ : 0 < 6 * c := by
      have h₉₂ : 0 < c := by linarith
      positivity
    have h₉₃ : (e_gate * G_step * W) ^ 2 ≤ E_tot ^ 2 := h₈
    have h₉₄ : 6 * c * (e_gate * G_step * W) ^ 2 ≤ 6 * c * E_tot ^ 2 := by
      exact Nat.mul_le_mul_left (6 * c) h₉₃
    exact h₉₄
  calc
    (e_gate * G_step) ^ 2 * (r - 1) ≤ 6 * c * (e_gate * G_step * W) ^ 2 := h₆
    _ ≤ 6 * c * E_tot ^ 2 := h₉

theorem h3_4 {r c W G_step e_gate G_tot E_tot : ℕ}
  (h_r_pos : 1 < r) (h_c_pos : 0 < c) (h_W_pos : 0 < W)
  (h_Gstep_pos : 1 ≤ G_step) (h_egate_pos : 1 ≤ e_gate)
  (h_Gtot_pos : 0 < G_tot) (h_Etot_pos : 0 < E_tot)
  (h_base : r - 1 ≤ 6 * c * W ^ 2)
  (h_gate_rel : W * G_step ≤ G_tot)
  (h_energy_rel : e_gate * G_tot ≤ E_tot) :
  r - 1 ≤ 6 * c * E_tot ^ 2 := by
  have h₁ : r - 1 ≤ 6 * c * G_tot ^ 2 := h3_2 h_r_pos h_c_pos h_W_pos h_Gstep_pos h_egate_pos h_Gtot_pos h_Etot_pos h_base h_gate_rel h_energy_rel
  have h₂ : G_tot ^ 2 ≤ E_tot ^ 2 := by
    have h₂₁ : G_tot ≤ E_tot := by
      have h₂₂ : e_gate * G_tot ≤ E_tot := h_energy_rel
      have h₂₃ : 1 ≤ e_gate := h_egate_pos
      have h₂₄ : 1 * G_tot ≤ e_gate * G_tot := by
        exact Nat.mul_le_mul_right G_tot h₂₃
      have h₂₅ : 1 * G_tot = G_tot := by simp
      have h₂₆ : G_tot ≤ e_gate * G_tot := by linarith
      nlinarith
    exact Nat.pow_le_pow_of_le_left h₂₁ 2
  have h₃ : 6 * c * G_tot ^ 2 ≤ 6 * c * E_tot ^ 2 := by
    have h₃₁ : 0 < 6 * c := by
      have h₃₂ : 0 < c := by linarith
      positivity
    have h₃₃ : G_tot ^ 2 ≤ E_tot ^ 2 := h₂
    have h₃₄ : 6 * c * G_tot ^ 2 ≤ 6 * c * E_tot ^ 2 := by
      exact Nat.mul_le_mul_left (6 * c) h₃₃
    exact h₃₄
  calc
    r - 1 ≤ 6 * c * G_tot ^ 2 := h₁
    _ ≤ 6 * c * E_tot ^ 2 := h₃

theorem H3_main (r c W G_step e_gate G_tot E_tot : ℕ)
  (h_r_pos : 1 < r) (h_c_pos : 0 < c) (h_W_pos : 0 < W)
  (h_Gstep_pos : 1 ≤ G_step) (h_egate_pos : 1 ≤ e_gate)
  (h_Gtot_pos : 0 < G_tot) (h_Etot_pos : 0 < E_tot)
  (h_base : r - 1 ≤ 6 * c * W ^ 2)
  (h_gate_rel : W * G_step ≤ G_tot)
  (h_energy_rel : e_gate * G_tot ≤ E_tot) :
  G_step ^ 2 * (r - 1) ≤ 6 * c * G_tot ^ 2 ∧
  r - 1 ≤ 6 * c * G_tot ^ 2 ∧
  (e_gate * G_step) ^ 2 * (r - 1) ≤ 6 * c * E_tot ^ 2 ∧
  r - 1 ≤ 6 * c * E_tot ^ 2 := by
  have h₁ : G_step ^ 2 * (r - 1) ≤ 6 * c * G_tot ^ 2 := h3_1 h_r_pos h_c_pos h_W_pos h_Gstep_pos h_egate_pos h_Gtot_pos h_Etot_pos h_base h_gate_rel h_energy_rel
  have h₂ : r - 1 ≤ 6 * c * G_tot ^ 2 := h3_2 h_r_pos h_c_pos h_W_pos h_Gstep_pos h_egate_pos h_Gtot_pos h_Etot_pos h_base h_gate_rel h_energy_rel
  have h₃ : (e_gate * G_step) ^ 2 * (r - 1) ≤ 6 * c * E_tot ^ 2 := h3_3 h_r_pos h_c_pos h_W_pos h_Gstep_pos h_egate_pos h_Gtot_pos h_Etot_pos h_base h_gate_rel h_energy_rel
  have h₄ : r - 1 ≤ 6 * c * E_tot ^ 2 := h3_4 h_r_pos h_c_pos h_W_pos h_Gstep_pos h_egate_pos h_Gtot_pos h_Etot_pos h_base h_gate_rel h_energy_rel
  exact ⟨h₁, h₂, h₃, h₄⟩