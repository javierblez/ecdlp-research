import Mathlib

/-!
# R1121 Step 2: Multi-Interval Partitioning & Unknown-Window Union Conservation (`ECDLP.R1121.H2`)

Scope: a purely arithmetic work-conservation lemma for partitioned interval
search.  When no short-interval promise is available for a general prime-order
ECDLP instance, the scalar range `[0, r)` is partitioned into `K >= 1`
candidate windows of width `N` with `r <= K * N`.  Running a kangaroo search
of work `W_win` (`4 * N <= W_win ^ 2`) per window incurs full-sweep work
`W_all >= K * W_win` and early-exit average work `W_avg >= K_hit * W_win`
with `K <= 2 * K_hit`.

This file proves:

1. Full-sweep conservation: `W_all ^ 2 >= 4 * K * r` (hence `W_all >= 2 *
   sqrt (K * r)`) and, since `K >= 1`, `W_all ^ 2 >= 4 * r`.
2. Early-exit average conservation: `W_avg ^ 2 >= K * r` (hence
   `W_avg >= sqrt (K * r)`) and, since `K >= 1`, `W_avg ^ 2 >= r`.

Thus window-splitting worsens total work by a factor of `sqrt(K)` rather
than breaking the `Omega(sqrt(r))` barrier.

The file exposes the theorem as a root `H2`, as the compatibility alias
`ECDLP_R1121_H2`, and as `ECDLP.R1121.H2` so that it can be composed directly
into a reduction `main` that expects either convention.
-/

/- Multi-interval partitioning conservation: under `K >= 1`, `r <= K * N`,
`4 * N <= W_win ^ 2`, `W_all >= K * W_win`, `W_avg >= K_hit * W_win` and
`K <= 2 * K_hit`, the full-sweep work satisfies `W_all ^ 2 >= 4 * K * r`
and `W_all ^ 2 >= 4 * r`, while the early-exit average work satisfies
`W_avg ^ 2 >= K * r` and `W_avg ^ 2 >= r`. -/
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

  -- ─── Full-sweep bound: W_all ^ 2 >= 4 * K * (K * N) >= 4 * K * r ───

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
        -- hB : (K * W_win) ^ 2 ≤ W_all ^ 2
        have h₁ : (K * W_win) * (K * W_win) ≤ W_all * W_all := hB
        linarith
      _ ≥ 4 * K * (K * N) := hC
      _ ≥ 4 * K * r := hD

  -- ─── Corollary: W_all ^ 2 >= 4 * r (since K >= 1) ───

  have hW_all_sq_ge_4r : W_all * W_all ≥ 4 * r := by
    calc
      W_all * W_all ≥ 4 * K * r := hW_all_sq_ge_4Kr
      _ ≥ 4 * r := by
        have h₁ : 4 * r ≤ 4 * K * r := by nlinarith [hK]
        linarith

  -- ─── Early-exit average bound: W_avg ^ 2 >= K * r >= r ───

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

  -- K ^ 2 <= 4 * K_hit ^ 2 from K <= 2 * K_hit (all quantities nonnegative).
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

  -- K * K * N >= K * r because K * N >= r and K >= 1.
  have hDavg : K * K * N ≥ K * r := by
    calc
      K * K * N = K * (K * N) := by ring
      _ ≥ K * r := Nat.mul_le_mul_left K hKN

  have hW_avg_sq_ge_Kr : W_avg * W_avg ≥ K * r := by
    calc
      W_avg * W_avg ≥ K * K * N := hCavg3
      _ ≥ K * r := hDavg

  -- ─── Corollary: W_avg ^ 2 >= r (since K >= 1) ───

  have hW_avg_sq_ge_r : W_avg * W_avg ≥ r := by
    calc
      W_avg * W_avg ≥ K * r := hW_avg_sq_ge_Kr
      _ ≥ r := by
        have h₁ : r ≤ K * r := by nlinarith [hK]
        linarith

  exact ⟨hW_all_sq_ge_4Kr, hW_all_sq_ge_4r, hW_avg_sq_ge_Kr, hW_avg_sq_ge_r⟩

/- Compatibility alias with the reduction-file naming convention. -/
theorem ECDLP_R1121_H2 (K N r W_win W_all W_avg K_hit : ℕ)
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
  exact H2 K N r W_win W_all W_avg K_hit hK hKN hWin hAll hAvg hKhit

namespace ECDLP
namespace R1121

/-- Namespaced theorem `ECDLP.R1121.H2`, the exact target of R1121 Step 2. -/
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
  exact _root_.H2 K N r W_win W_all W_avg K_hit hK hKN hWin hAll hAvg hKhit

end R1121
end ECDLP
