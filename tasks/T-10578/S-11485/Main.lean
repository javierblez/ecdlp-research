import Mathlib

open Nat

/-- Maurer-Wolf Smoothness Barrier (ECDLP.R1110.H3) -/

theorem ECDLP_R1110_H3_main {m Q_CDH T_CDH W_sub q : ℕ}
  (hm : m ≥ 1)
  (hQ : Q_CDH ≥ m)
  (hWsub : W_sub * W_sub ≥ q)
  (hW : m * T_CDH + W_sub ≤ Q_CDH * T_CDH + W_sub)
  : (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) ≥ m * m * (T_CDH * T_CDH) + q := by
  have h₁ : Q_CDH * T_CDH ≥ m * T_CDH := by
    exact Nat.mul_le_mul_right T_CDH hQ
  have h₂ : m * T_CDH + W_sub ≤ Q_CDH * T_CDH + W_sub := by
    exact Nat.add_le_add_right h₁ W_sub
  have h₃ : (m * T_CDH + W_sub) * (m * T_CDH + W_sub) ≤ (Q_CDH * T_CDH + W_sub) * (m * T_CDH + W_sub) := by
    exact Nat.mul_le_mul_right (m * T_CDH + W_sub) h₂
  have h₄ : (Q_CDH * T_CDH + W_sub) * (m * T_CDH + W_sub) ≤ (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) := by
    exact Nat.mul_le_mul_left (Q_CDH * T_CDH + W_sub) h₂
  have h₅ : (m * T_CDH + W_sub) * (m * T_CDH + W_sub) ≤ (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) := by
    calc
      (m * T_CDH + W_sub) * (m * T_CDH + W_sub) ≤ (Q_CDH * T_CDH + W_sub) * (m * T_CDH + W_sub) := h₃
      _ ≤ (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) := h₄
  have h₆ : (m * T_CDH + W_sub) * (m * T_CDH + W_sub) = m * m * (T_CDH * T_CDH) + 2 * m * T_CDH * W_sub + W_sub * W_sub := by
    have h₇ : (m * T_CDH + W_sub) * (m * T_CDH + W_sub) = (m * T_CDH) * (m * T_CDH) + (m * T_CDH) * W_sub + W_sub * (m * T_CDH) + W_sub * W_sub := by
      simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
      <;> ring
      <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      <;> ring
      <;> omega
    have h₈ : (m * T_CDH) * (m * T_CDH) + (m * T_CDH) * W_sub + W_sub * (m * T_CDH) + W_sub * W_sub = m * m * (T_CDH * T_CDH) + 2 * m * T_CDH * W_sub + W_sub * W_sub := by
      have h₉ : (m * T_CDH) * (m * T_CDH) = m * m * (T_CDH * T_CDH) := by
        ring
        <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        <;> ring
        <;> omega
      have h₁₀ : (m * T_CDH) * W_sub + W_sub * (m * T_CDH) = 2 * m * T_CDH * W_sub := by
        have h₁₁ : (m * T_CDH) * W_sub = m * T_CDH * W_sub := by ring
        have h₁₂ : W_sub * (m * T_CDH) = m * T_CDH * W_sub := by
          ring
          <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          <;> ring
          <;> omega
        calc
          (m * T_CDH) * W_sub + W_sub * (m * T_CDH) = m * T_CDH * W_sub + m * T_CDH * W_sub := by rw [h₁₁, h₁₂]
          _ = 2 * (m * T_CDH * W_sub) := by
            ring
            <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            <;> ring
            <;> omega
          _ = 2 * m * T_CDH * W_sub := by
            ring
            <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            <;> ring
            <;> omega
      calc
        (m * T_CDH) * (m * T_CDH) + (m * T_CDH) * W_sub + W_sub * (m * T_CDH) + W_sub * W_sub =
            (m * T_CDH) * (m * T_CDH) + ((m * T_CDH) * W_sub + W_sub * (m * T_CDH)) + W_sub * W_sub := by
          simp [Nat.add_assoc]
          <;> ring
          <;> omega
        _ = (m * T_CDH) * (m * T_CDH) + (2 * m * T_CDH * W_sub) + W_sub * W_sub := by rw [h₁₀]
        _ = m * m * (T_CDH * T_CDH) + 2 * m * T_CDH * W_sub + W_sub * W_sub := by
          rw [h₉]
          <;> ring
          <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          <;> ring
          <;> omega
    calc
      (m * T_CDH + W_sub) * (m * T_CDH + W_sub) = (m * T_CDH) * (m * T_CDH) + (m * T_CDH) * W_sub + W_sub * (m * T_CDH) + W_sub * W_sub := by rw [h₇]
      _ = m * m * (T_CDH * T_CDH) + 2 * m * T_CDH * W_sub + W_sub * W_sub := by rw [h₈]
  have h₇ : m * m * (T_CDH * T_CDH) + 2 * m * T_CDH * W_sub + W_sub * W_sub ≥ m * m * (T_CDH * T_CDH) + q := by
    have h₈ : W_sub * W_sub ≥ q := hWsub
    have h₉ : 2 * m * T_CDH * W_sub ≥ 0 := by positivity
    have h₁₀ : 2 * m * T_CDH * W_sub + W_sub * W_sub ≥ q := by
      calc
        2 * m * T_CDH * W_sub + W_sub * W_sub ≥ 0 + W_sub * W_sub := by
          exact Nat.add_le_add_right h₉ (W_sub * W_sub)
        _ = W_sub * W_sub := by simp
        _ ≥ q := h₈
    have h₁₁ : m * m * (T_CDH * T_CDH) + (2 * m * T_CDH * W_sub + W_sub * W_sub) ≥ m * m * (T_CDH * T_CDH) + q := by
      exact Nat.add_le_add_left h₁₀ (m * m * (T_CDH * T_CDH))
    calc
      m * m * (T_CDH * T_CDH) + 2 * m * T_CDH * W_sub + W_sub * W_sub = m * m * (T_CDH * T_CDH) + (2 * m * T_CDH * W_sub + W_sub * W_sub) := by
        simp [Nat.add_assoc]
        <;> ring
        <;> omega
      _ ≥ m * m * (T_CDH * T_CDH) + q := h₁₁
  have h₈ : (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) ≥ m * m * (T_CDH * T_CDH) + q := by
    calc
      (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) ≥ (m * T_CDH + W_sub) * (m * T_CDH + W_sub) := by
        exact Nat.le_of_not_gt fun h => by
          have h₉ : (m * T_CDH + W_sub) * (m * T_CDH + W_sub) > (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) := h
          have h₁₀ : (m * T_CDH + W_sub) * (m * T_CDH + W_sub) ≤ (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) := h₅
          omega
      _ = m * m * (T_CDH * T_CDH) + 2 * m * T_CDH * W_sub + W_sub * W_sub := by
        rw [h₆]
      _ ≥ m * m * (T_CDH * T_CDH) + q := h₇
  exact h₈

theorem ECDLP_R1110_H3_collapse {m Q_CDH T_CDH W_sub q c r : ℕ}
  (hm : m ≥ 1)
  (hQ : Q_CDH ≥ m)
  (hWsub : W_sub * W_sub ≥ q)
  (hW : m * T_CDH + W_sub ≤ Q_CDH * T_CDH + W_sub)
  (hc : c * q ≥ r)
  : c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ r := by
  have h₁ : (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) ≥ m * m * (T_CDH * T_CDH) + q := by
    apply ECDLP_R1110_H3_main hm hQ hWsub hW
  have h₂ : c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ c * (m * m * (T_CDH * T_CDH) + q) := by
    exact Nat.mul_le_mul_left c h₁
  have h₃ : c * (m * m * (T_CDH * T_CDH) + q) = c * (m * m * (T_CDH * T_CDH)) + c * q := by
    calc
      c * (m * m * (T_CDH * T_CDH) + q) = c * (m * m * (T_CDH * T_CDH)) + c * q := by
        rw [Nat.mul_add]
        <;> ring
        <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        <;> ring
        <;> omega
      _ = c * (m * m * (T_CDH * T_CDH)) + c * q := by rfl
  have h₄ : c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ c * (m * m * (T_CDH * T_CDH)) + c * q := by
    calc
      c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ c * (m * m * (T_CDH * T_CDH) + q) := h₂
      _ = c * (m * m * (T_CDH * T_CDH)) + c * q := by rw [h₃]
      _ ≥ c * (m * m * (T_CDH * T_CDH)) + c * q := by
        simp [Nat.le_refl]
  have h₅ : c * (m * m * (T_CDH * T_CDH)) + c * q ≥ c * q := by
    have h₆ : c * (m * m * (T_CDH * T_CDH)) ≥ 0 := by positivity
    have h₇ : c * (m * m * (T_CDH * T_CDH)) + c * q ≥ c * q := by
      omega
    exact h₇
  have h₆ : c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ c * q := by
    calc
      c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ c * (m * m * (T_CDH * T_CDH)) + c * q := h₄
      _ ≥ c * q := h₅
  have h₇ : c * q ≥ r := hc
  calc
    c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ c * q := h₆
    _ ≥ r := h₇

theorem ECDLP_R1110_H3_T_CDH_one {m Q_CDH W_sub q c r : ℕ}
  (hm : m ≥ 1)
  (hQ : Q_CDH ≥ m)
  (hWsub : W_sub * W_sub ≥ q)
  (hW : m * 1 + W_sub ≤ Q_CDH * 1 + W_sub)
  (hc : c * q ≥ r)
  : c * ((Q_CDH * 1 + W_sub) * (Q_CDH * 1 + W_sub)) ≥ r := by
  have h₁ : c * ((Q_CDH * 1 + W_sub) * (Q_CDH * 1 + W_sub)) ≥ r := by
    have h₂ : c * ((Q_CDH * 1 + W_sub) * (Q_CDH * 1 + W_sub)) ≥ r := by
      apply ECDLP_R1110_H3_collapse hm hQ hWsub hW hc
    exact h₂
  exact h₁

theorem ECDLP_R1110_H3 {m Q_CDH T_CDH W_sub q c r : ℕ}
  (hm : m ≥ 1)
  (hQ : Q_CDH ≥ m)
  (hWsub : W_sub * W_sub ≥ q)
  (hW : m * T_CDH + W_sub ≤ Q_CDH * T_CDH + W_sub)
  (hc : c * q ≥ r)
  : (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) ≥ m * m * (T_CDH * T_CDH) + q ∧
    c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ r := by
  have h₁ : (Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub) ≥ m * m * (T_CDH * T_CDH) + q := by
    apply ECDLP_R1110_H3_main hm hQ hWsub hW
  have h₂ : c * ((Q_CDH * T_CDH + W_sub) * (Q_CDH * T_CDH + W_sub)) ≥ r := by
    apply ECDLP_R1110_H3_collapse hm hQ hWsub hW hc
  exact ⟨h₁, h₂⟩