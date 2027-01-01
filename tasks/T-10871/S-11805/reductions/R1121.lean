import Mathlib
import Mathlib.Tactic

/-!
# R1121 Step 3: Distinguished-Point Kangaroo Overhead & Full-Order Collapse (`ECDLP.R1121.H3`)

Scope: a purely arithmetic work-conservation lemma for distinguished-point
(DP) kangaroo search.  Let `N` be the promised scalar interval length, `D ≥ 1`
the DP spacing, `S` the DP table size with `W_kang ≤ S * D`, and
`W_DP ≥ W_kang + D` the total DP work.  Under `4 * N ≤ W_kang^2`, we prove

* `4 * N + D^2 ≤ W_DP^2`,
* `4 * N ≤ (S * D)^2`,
* and, at full order `r ≤ N`, `4 * r + D^2 ≤ W_DP^2` and `4 * r ≤ W_DP^2`.

The file also contains the earlier R1121 steps H1 (short-interval
tame-wild kangaroo) and H2 (multi-interval partitioning) so that the single
reduction `main` states the complete R1121 package.  All proofs are zero
`sorry` and use only standard Lean/Mathlib axioms.
-/

namespace ECDLP
namespace R1121

/-- Integer AM-GM inequality: for any natural numbers `a b`, `(a+b)^2 ≥ 4ab`. -/
lemma ECDLP_R1121_amgm_sq (a b : ℕ) : (a + b) ^ 2 ≥ 4 * a * b := by
  have h₁ : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
    ring
  have h₂ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
    have h₃ : a ≤ b ∨ b ≤ a := by
      by_cases h : a ≤ b
      · exact Or.inl h
      · exact Or.inr (by omega)
    cases h₃ with
    | inl h₃ =>
      have h₄ : b = a + (b - a) := by
        have h₅ : a ≤ b := h₃
        have h₆ : a + (b - a) = b := by
          have h₇ : a ≤ b := h₃
          omega
        omega
      have h₅ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
        rw [h₄]
        ring_nf at *
        <;>
        (try omega) <;>
        (try nlinarith)
      exact h₅
    | inr h₃ =>
      have h₄ : a = b + (a - b) := by
        have h₅ : b ≤ a := h₃
        have h₆ : b + (a - b) = a := by
          have h₇ : b ≤ a := h₃
          omega
        omega
      have h₅ : a ^ 2 + b ^ 2 ≥ 2 * a * b := by
        rw [h₄]
        ring_nf at *
        <;>
        (try omega) <;>
        (try nlinarith)
      exact h₅

  have h₃ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
    have h₄ : a ^ 2 + b ^ 2 ≥ 2 * a * b := h₂
    have h₅ : a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by ring
    have h₆ : (a ^ 2 + b ^ 2) + 2 * a * b ≥ 2 * a * b + 2 * a * b := by
      have h₇ : a ^ 2 + b ^ 2 ≥ 2 * a * b := h₄
      omega
    have h₇ : 2 * a * b + 2 * a * b = 4 * a * b := by ring
    have h₈ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
      have h₉ : a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by rw [h₅]
      have h₁₀ : (a ^ 2 + b ^ 2) + 2 * a * b ≥ 2 * a * b + 2 * a * b := h₆
      have h₁₁ : 2 * a * b + 2 * a * b = 4 * a * b := by rw [h₇]
      have h₁₂ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by
        calc
          a ^ 2 + 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) + 2 * a * b := by rw [h₅]
          _ ≥ 2 * a * b + 2 * a * b := h₆
          _ = 4 * a * b := by rw [h₇]
      exact h₁₂
    exact h₈

  have h₄ : (a + b) ^ 2 ≥ 4 * a * b := by
    have h₅ : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by rw [h₁]
    have h₆ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := h₃
    have h₇ : (a + b) ^ 2 ≥ 4 * a * b := by
      calc
        (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by rw [h₁]
        _ ≥ 4 * a * b := h₃
    exact h₇
  exact h₄

/-- R1121 Step 1: short-interval tame-wild kangaroo work conservation. -/
theorem H1 (N m T V W : ℕ) (h₁ : N ≤ m * T) (h₂ : m ≤ V) (h₃ : T + V ≤ W) :
    4 * N ≤ W ^ 2 := by
  have h₄ : m * T ≤ T * V := by
    have h₄₁ : m ≤ V := h₂
    have h₄₂ : m * T ≤ V * T := by
      exact Nat.mul_le_mul_right T h₄₁
    have h₄₃ : V * T = T * V := by ring
    rw [h₄₃] at h₄₂
    exact h₄₂

  have h₅ : N ≤ T * V := by
    calc
      N ≤ m * T := h₁
      _ ≤ T * V := h₄

  have h₆ : 4 * (T * V) ≤ (T + V) ^ 2 := by
    have h₆₁ : (T + V) ^ 2 ≥ 4 * T * V := ECDLP_R1121_amgm_sq T V
    have h₆₂ : 4 * T * V = 4 * (T * V) := by ring
    have h₆₃ : 4 * (T * V) ≤ (T + V) ^ 2 := by
      calc
        4 * (T * V) = 4 * T * V := by rw [h₆₂]
        _ ≤ (T + V) ^ 2 := h₆₁
    exact h₆₃

  have h₇ : 4 * N ≤ (T + V) ^ 2 := by
    calc
      4 * N ≤ 4 * (T * V) := Nat.mul_le_mul_left 4 h₅
      _ ≤ (T + V) ^ 2 := h₆

  have h₈ : (T + V) ^ 2 ≤ W ^ 2 := by
    calc
      (T + V) ^ 2 = (T + V) * (T + V) := by ring
      _ ≤ W * (T + V) := Nat.mul_le_mul_right (T + V) h₃
      _ ≤ W * W := Nat.mul_le_mul_left W h₃
      _ = W ^ 2 := by ring

  exact le_trans h₇ h₈

/-- R1121 Step 2: multi-interval partitioning and early-exit conservation. -/
theorem H2 (K N r W_win W_all W_avg K_hit : ℕ)
    (hK : 1 ≤ K)
    (hKN : r ≤ K * N)
    (hWin : 4 * N ≤ W_win * W_win)
    (hAll : K * W_win ≤ W_all)
    (hAvg : K_hit * W_win ≤ W_avg)
    (hKhit : K ≤ 2 * K_hit) :
    4 * K * r ≤ W_all * W_all ∧
    4 * r ≤ W_all * W_all ∧
    K * r ≤ W_avg * W_avg ∧
    r ≤ W_avg * W_avg := by
  have hAllGe : K * W_win ≤ W_all := hAll
  have hAvgGe : K_hit * W_win ≤ W_avg := hAvg

  have hB : (K * W_win) * (K * W_win) ≤ W_all * W_all := by
    calc
      (K * W_win) * (K * W_win) ≤ (K * W_win) * W_all := by
        exact Nat.mul_le_mul_left (K * W_win) hAllGe
      _ = W_all * (K * W_win) := by ring
      _ ≤ W_all * W_all := by
        exact Nat.mul_le_mul_left W_all hAllGe

  have hC : (K * W_win) * (K * W_win) ≥ 4 * K * (K * N) := by
    calc
      (K * W_win) * (K * W_win) = K * K * (W_win * W_win) := by ring
      _ ≥ K * K * (4 * N) := Nat.mul_le_mul_left (K * K) hWin
      _ = 4 * K * (K * N) := by ring

  have hD : 4 * K * (K * N) ≥ 4 * K * r := by
    calc
      4 * K * (K * N) = (4 * K) * (K * N) := by ring
      _ ≥ (4 * K) * r := Nat.mul_le_mul_left (4 * K) hKN
      _ = 4 * K * r := by ring

  have hW_all_sq_ge_4Kr : W_all * W_all ≥ 4 * K * r := by
    calc
      W_all * W_all ≥ (K * W_win) * (K * W_win) := by
        have h₁ : (K * W_win) * (K * W_win) ≤ W_all * W_all := hB
        linarith
      _ ≥ 4 * K * (K * N) := hC
      _ ≥ 4 * K * r := hD

  have hW_all_sq_ge_4r : W_all * W_all ≥ 4 * r := by
    calc
      W_all * W_all ≥ 4 * K * r := hW_all_sq_ge_4Kr
      _ ≥ 4 * r := by
        have h₁ : 4 * r ≤ 4 * K * r := by nlinarith [hK]
        linarith

  have hBavg : (K_hit * W_win) * (K_hit * W_win) ≤ W_avg * W_avg := by
    calc
      (K_hit * W_win) * (K_hit * W_win) ≤ (K_hit * W_win) * W_avg := by
        exact Nat.mul_le_mul_left (K_hit * W_win) hAvgGe
      _ = W_avg * (K_hit * W_win) := by ring
      _ ≤ W_avg * W_avg := by
        exact Nat.mul_le_mul_left W_avg hAvgGe

  have hCavg : (K_hit * W_win) * (K_hit * W_win) ≥ 4 * K_hit * (K_hit * N) := by
    calc
      (K_hit * W_win) * (K_hit * W_win) = K_hit * K_hit * (W_win * W_win) := by ring
      _ ≥ K_hit * K_hit * (4 * N) := Nat.mul_le_mul_left (K_hit * K_hit) hWin
      _ = 4 * K_hit * (K_hit * N) := by ring

  have hKsq : K * K ≤ 4 * K_hit * K_hit := by
    calc
      K * K ≤ K * (2 * K_hit) := Nat.mul_le_mul_left K hKhit
      _ = (2 * K_hit) * K := by ring
      _ ≤ (2 * K_hit) * (2 * K_hit) := Nat.mul_le_mul_left (2 * K_hit) hKhit
      _ = 4 * K_hit * K_hit := by ring

  have hCavg2 : 4 * K_hit * (K_hit * N) ≥ K * K * N := by
    calc
      4 * K_hit * (K_hit * N) = (4 * K_hit * K_hit) * N := by ring
      _ = N * (4 * K_hit * K_hit) := by ring
      _ ≥ N * (K * K) := Nat.mul_le_mul_left N hKsq
      _ = K * K * N := by ring

  have hCavg3 : W_avg * W_avg ≥ K * K * N := by
    calc
      W_avg * W_avg ≥ (K_hit * W_win) * (K_hit * W_win) := by
        have h₁ : (K_hit * W_win) * (K_hit * W_win) ≤ W_avg * W_avg := hBavg
        linarith
      _ ≥ 4 * K_hit * (K_hit * N) := hCavg
      _ ≥ K * K * N := hCavg2

  have hDavg : K * K * N ≥ K * r := by
    calc
      K * K * N = K * (K * N) := by ring
      _ ≥ K * r := Nat.mul_le_mul_left K hKN

  have hW_avg_sq_ge_Kr : W_avg * W_avg ≥ K * r := by
    calc
      W_avg * W_avg ≥ K * K * N := hCavg3
      _ ≥ K * r := hDavg

  have hW_avg_sq_ge_r : W_avg * W_avg ≥ r := by
    calc
      W_avg * W_avg ≥ K * r := hW_avg_sq_ge_Kr
      _ ≥ r := by
        have h₁ : r ≤ K * r := by nlinarith [hK]
        linarith

  exact ⟨hW_all_sq_ge_4Kr, hW_all_sq_ge_4r, hW_avg_sq_ge_Kr, hW_avg_sq_ge_r⟩

/-- R1121 Step 3: DP spacing, table size and full-order collapse. -/
theorem H3 (N D S W_kang W_DP r : ℕ)
    (hD : 1 ≤ D)
    (hWk : W_kang ≤ S * D)
    (hWd : W_kang + D ≤ W_DP)
    (hN : 4 * N ≤ W_kang * W_kang)
    (hfull : r ≤ N) :
    4 * N + D * D ≤ W_DP * W_DP ∧
    4 * N ≤ (S * D) * (S * D) ∧
    4 * r + D * D ≤ W_DP * W_DP ∧
    4 * r ≤ W_DP * W_DP := by
  have hWk_sq : W_kang * W_kang ≤ (S * D) * (S * D) := by
    calc
      W_kang * W_kang ≤ W_kang * (S * D) := Nat.mul_le_mul_left W_kang hWk
      _ = (S * D) * W_kang := by ring
      _ ≤ (S * D) * (S * D) := Nat.mul_le_mul_left (S * D) hWk
  have h4N_sq : 4 * N ≤ (S * D) * (S * D) := by
    calc
      4 * N ≤ W_kang * W_kang := hN
      _ ≤ (S * D) * (S * D) := hWk_sq
  have hsum_sq : (W_kang + D) * (W_kang + D) ≤ W_DP * W_DP := by
    calc
      (W_kang + D) * (W_kang + D) ≤ W_DP * (W_kang + D) :=
        Nat.mul_le_mul_right (W_kang + D) hWd
      _ ≤ W_DP * W_DP := Nat.mul_le_mul_left W_DP hWd
  have hcross : W_kang * W_kang + D * D ≤ (W_kang + D) * (W_kang + D) := by
    have h : (W_kang + D) * (W_kang + D) =
        W_kang * W_kang + 2 * W_kang * D + D * D := by ring
    rw [h]
    have hnonneg : 0 ≤ 2 * W_kang * D := Nat.zero_le _
    nlinarith
  have h1 : 4 * N + D * D ≤ W_DP * W_DP := by
    calc
      4 * N + D * D ≤ W_kang * W_kang + D * D :=
        Nat.add_le_add_right hN (D * D)
      _ ≤ (W_kang + D) * (W_kang + D) := hcross
      _ ≤ W_DP * W_DP := hsum_sq
  have h4r_le_4N : 4 * r ≤ 4 * N := Nat.mul_le_mul_left 4 hfull
  have h3 : 4 * r + D * D ≤ W_DP * W_DP := by
    calc
      4 * r + D * D ≤ 4 * N + D * D :=
        Nat.add_le_add_right h4r_le_4N (D * D)
      _ ≤ W_DP * W_DP := h1
  have h4 : 4 * r ≤ W_DP * W_DP := by
    calc
      4 * r ≤ 4 * r + D * D := Nat.le_add_right (4 * r) (D * D)
      _ = D * D + 4 * r := by ring
      _ ≤ W_DP * W_DP := by simpa [Nat.add_comm] using h3
  exact ⟨h1, h4N_sq, h3, h4⟩

/-- Complete R1121 package: H1, H2 and H3 together. -/
theorem main
    (N1 m T V W_kang W_par : ℕ)
    (h1a : N1 ≤ m * T) (h1b : m ≤ V)
    (h1c : T + V ≤ W_kang) (h1d : T + V ≤ W_par)
    (K N2 r W_win W_all W_avg K_hit : ℕ)
    (h2a : 1 ≤ K) (h2b : r ≤ K * N2)
    (h2c : 4 * N2 ≤ W_win * W_win)
    (h2d : K * W_win ≤ W_all)
    (h2e : K_hit * W_win ≤ W_avg)
    (h2f : K ≤ 2 * K_hit)
    (N3 D S W_DP : ℕ)
    (h3a : 1 ≤ D) (h3b : W_kang ≤ S * D)
    (h3c : W_kang + D ≤ W_DP)
    (h3d : 4 * N3 ≤ W_kang * W_kang)
    (h3e : r ≤ N3) :
    (4 * N1 ≤ W_kang ^ 2 ∧ 4 * N1 ≤ W_par ^ 2) ∧
    (4 * K * r ≤ W_all * W_all ∧ 4 * r ≤ W_all * W_all ∧
     K * r ≤ W_avg * W_avg ∧ r ≤ W_avg * W_avg) ∧
    (4 * N3 + D * D ≤ W_DP * W_DP ∧
     4 * N3 ≤ (S * D) * (S * D) ∧
     4 * r + D * D ≤ W_DP * W_DP ∧
     4 * r ≤ W_DP * W_DP) := by
  constructor
  · constructor
    · exact H1 N1 m T V W_kang h1a h1b h1c
    · exact H1 N1 m T V W_par h1a h1b h1d
  constructor
  · exact H2 K N2 r W_win W_all W_avg K_hit h2a h2b h2c h2d h2e h2f
  · exact H3 N3 D S W_kang W_DP r h3a h3b h3c h3d h3e

end R1121
end ECDLP

/-- Compatibility aliases with the reduction-file naming convention. -/
theorem ECDLP_R1121_H1 (N m T V W : ℕ)
    (h₁ : N ≤ m * T) (h₂ : m ≤ V) (h₃ : T + V ≤ W) :
    4 * N ≤ W ^ 2 :=
  ECDLP.R1121.H1 N m T V W h₁ h₂ h₃

theorem ECDLP_R1121_H2 (K N r W_win W_all W_avg K_hit : ℕ)
    (hK : 1 ≤ K) (hKN : r ≤ K * N)
    (hWin : 4 * N ≤ W_win * W_win)
    (hAll : K * W_win ≤ W_all)
    (hAvg : K_hit * W_win ≤ W_avg)
    (hKhit : K ≤ 2 * K_hit) :
    4 * K * r ≤ W_all * W_all ∧
    4 * r ≤ W_all * W_all ∧
    K * r ≤ W_avg * W_avg ∧
    r ≤ W_avg * W_avg :=
  ECDLP.R1121.H2 K N r W_win W_all W_avg K_hit hK hKN hWin hAll hAvg hKhit

theorem ECDLP_R1121_H3 (N D S W_kang W_DP r : ℕ)
    (hD : 1 ≤ D) (hWk : W_kang ≤ S * D)
    (hWd : W_kang + D ≤ W_DP)
    (hN : 4 * N ≤ W_kang * W_kang)
    (hfull : r ≤ N) :
    4 * N + D * D ≤ W_DP * W_DP ∧
    4 * N ≤ (S * D) * (S * D) ∧
    4 * r + D * D ≤ W_DP * W_DP ∧
    4 * r ≤ W_DP * W_DP :=
  ECDLP.R1121.H3 N D S W_kang W_DP r hD hWk hWd hN hfull

theorem ECDLP_R1121_main
    (N1 m T V W_kang W_par : ℕ)
    (h1a : N1 ≤ m * T) (h1b : m ≤ V)
    (h1c : T + V ≤ W_kang) (h1d : T + V ≤ W_par)
    (K N2 r W_win W_all W_avg K_hit : ℕ)
    (h2a : 1 ≤ K) (h2b : r ≤ K * N2)
    (h2c : 4 * N2 ≤ W_win * W_win)
    (h2d : K * W_win ≤ W_all)
    (h2e : K_hit * W_win ≤ W_avg)
    (h2f : K ≤ 2 * K_hit)
    (N3 D S W_DP : ℕ)
    (h3a : 1 ≤ D) (h3b : W_kang ≤ S * D)
    (h3c : W_kang + D ≤ W_DP)
    (h3d : 4 * N3 ≤ W_kang * W_kang)
    (h3e : r ≤ N3) :
    (4 * N1 ≤ W_kang ^ 2 ∧ 4 * N1 ≤ W_par ^ 2) ∧
    (4 * K * r ≤ W_all * W_all ∧ 4 * r ≤ W_all * W_all ∧
     K * r ≤ W_avg * W_avg ∧ r ≤ W_avg * W_avg) ∧
    (4 * N3 + D * D ≤ W_DP * W_DP ∧
     4 * N3 ≤ (S * D) * (S * D) ∧
     4 * r + D * D ≤ W_DP * W_DP ∧
     4 * r ≤ W_DP * W_DP) :=
  ECDLP.R1121.main N1 m T V W_kang W_par h1a h1b h1c h1d
    K N2 r W_win W_all W_avg K_hit h2a h2b h2c h2d h2e h2f
    N3 D S W_DP h3a h3b h3c h3d h3e
