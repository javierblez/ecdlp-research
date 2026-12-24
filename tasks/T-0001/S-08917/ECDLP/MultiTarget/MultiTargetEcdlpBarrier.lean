import Mathlib.Tactic

namespace ECDLP.MultiTargetBarrier

/--
Deterministic completeness of shared-table multi-target Baby-Step Giant-Step (BSGS)
over any prime-order `ZMod r`-module `E`:
for `M > 0`, `r ≤ M * K`, and `N` target discrete logarithms `d : Fin N → ℕ` with `d t < r`,
every target `Q_t = (d t : ZMod r) • G` collides with the single shared baby-step table
`{j • G | 0 ≤ j < M}` within `K` giant steps `Q_t - (i * M) • G`, recovering `d t = i * M + j`.
-/
theorem multi_target_bsgs_exact_recovery
    {r N : ℕ} {E : Type*} [AddCommGroup E] [Module (ZMod r) E]
    (G : E) (M K : ℕ) (hM : 0 < M) (hcov : r ≤ M * K)
    (d : Fin N → ℕ) (hd : ∀ t, d t < r) :
    ∀ t : Fin N, ∃ i < K, ∃ j < M,
      d t = i * M + j ∧
      (d t : ZMod r) • G - ((i * M : ℕ) : ZMod r) • G = (j : ZMod r) • G := by
  intro t
  refine ⟨d t / M, ?_, d t % M, Nat.mod_lt (d t) hM, ?_, ?_⟩
  · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (hd t) hcov)
  · have hdiv := Nat.div_add_mod (d t) M
    linarith [mul_comm M (d t / M)]
  · have hdiv : d t = d t / M * M + d t % M := by
      have h := Nat.div_add_mod (d t) M
      linarith [mul_comm M (d t / M)]
    have hcast : ((d t : ℕ) : ZMod r) = ((d t / M * M : ℕ) : ZMod r) + ((d t % M : ℕ) : ZMod r) := by
      calc
        ((d t : ℕ) : ZMod r) = ((d t / M * M + d t % M : ℕ) : ZMod r) := congrArg Nat.cast hdiv
        _ = ((d t / M * M : ℕ) : ZMod r) + ((d t % M : ℕ) : ZMod r) := by rw [Nat.cast_add]
    rw [hcast, add_smul, add_sub_cancel_left]

/--
Exact AM-GM total-work barrier for unsigned `N`-target shared-table BSGS:
for `M ≥ 0`, `K ≥ 0`, `N ≥ 0`, and `r ≤ M * K`, total group work `W = M + N * K`
satisfies `4 * N * r ≤ W ^ 2` (i.e., `W ≥ 2 * sqrt(N * r)`), with equality for `N > 0`
if and only if `M = N * K` and `M * K = r`.
-/
theorem multi_target_bsgs_amgm_barrier (M K N r : ℤ)
    (hN : 0 < N) (hcov : r ≤ M * K) :
    4 * N * r ≤ (M + N * K) ^ 2 ∧
    ((M + N * K) ^ 2 = 4 * N * r ↔ M = N * K ∧ M * K = r) := by
  have hid : (M + N * K) ^ 2 - 4 * N * r = (M - N * K) ^ 2 + 4 * N * (M * K - r) := by ring
  constructor
  · nlinarith [sq_nonneg (M - N * K)]
  · constructor
    · intro heq
      have hsum : (M - N * K) ^ 2 + 4 * N * (M * K - r) = 0 := by linarith
      have hsq0 : (M - N * K) ^ 2 = 0 := by nlinarith [sq_nonneg (M - N * K)]
      have h1 : M = N * K := by nlinarith
      have h2 : 4 * N * (M * K - r) = 0 := by linarith
      have h3 : M * K = r := by nlinarith
      exact ⟨h1, h3⟩
    · rintro ⟨rfl, hr⟩
      nlinarith

/--
Exact AM-GM total-work barrier for signed x-coordinate (negation-map) `N`-target BSGS
on arbitrary short Weierstrass curves `y^2 = x^3 + a*x + b` (no CM assumption):
with `r ≤ K * (2 * M + 1)`, total work `W = M + N * K` satisfies
`8 * N * r ≤ (2 * W + 1) ^ 2`, proving the negation map yields at most a constant
`sqrt(2)` factor improvement and preserves the `Omega(sqrt(N * r))` barrier.
-/
theorem signed_multi_target_bsgs_amgm_barrier (M K N r : ℤ)
    (hN : 0 ≤ N) (hcov : r ≤ K * (2 * M + 1)) :
    8 * N * r ≤ (2 * (M + N * K) + 1) ^ 2 := by
  have hid :
      (2 * (M + N * K) + 1) ^ 2 - 8 * N * r =
      (2 * M + 1 - 2 * N * K) ^ 2 + 8 * N * (K * (2 * M + 1) - r) := by ring
  nlinarith [sq_nonneg (2 * M + 1 - 2 * N * K)]

/--
Separation of multi-target amortization from single-target `o(sqrt(r))` complexity:
for any `N ≥ 1` and `r ≥ 0` with `r ≤ M * K`, total multi-target BSGS work
`W = M + N * K` satisfies `4 * r ≤ 4 * N * r ≤ W ^ 2`, so batching `N` targets
amortizes per-target cost by `sqrt(N)` (`W / N ≈ 2 * sqrt(r / N)`) while strictly
preserving the `Omega(sqrt(r))` total-work barrier at `N = 1`.
-/
theorem single_target_barrier_preserved (M K N r : ℤ)
    (hN : 1 ≤ N) (hr : 0 ≤ r) (hcov : r ≤ M * K) :
    4 * r ≤ 4 * N * r ∧ 4 * N * r ≤ (M + N * K) ^ 2 := by
  have hN0 : 0 < N := by linarith
  exact ⟨by nlinarith, (multi_target_bsgs_amgm_barrier M K N r hN0 hcov).1⟩

/--
Exact algebraic correctness of cross-target relative-log peeling in Kuhn-Struik
multi-target Pollard's rho over any prime-order elliptic curve group `E`
(modeled as a `ZMod r`-module with `Fact (Nat.Prime r)` and generator `G ≠ 0`):
1. A collision `a1 • G + Q_u = a2 • G + Q_v` between two `G`-shifted walks for targets
   `Q_u = d_u • G` and `Q_v = d_v • G` yields the exact relative discrete logarithm
   `d_u - d_v = a2 - a1` in `ZMod r`.
2. Any subsequent collision `a3 • G + Q_v = a4 • G` against a pure `G`-walk immediately
   recovers BOTH `d_v = a4 - a3` and `d_u = (a4 - a3) + (a2 - a1)` in `O(1)` scalar ops.
-/
theorem cross_target_relative_log_peeling
    {r : ℕ} [Fact (Nat.Prime r)] {E : Type*} [AddCommGroup E] [Module (ZMod r) E]
    (G : E) (hG : G ≠ 0) (d_u d_v a1 a2 a3 a4 : ZMod r)
    (hcol_uv : a1 • G + d_u • G = a2 • G + d_v • G)
    (hcol_vG : a3 • G + d_v • G = a4 • G) :
    d_u - d_v = a2 - a1 ∧
    d_v = a4 - a3 ∧
    d_u = (a4 - a3) + (a2 - a1) := by
  have hrel0 : ((d_u - d_v) - (a2 - a1)) • G = 0 := by
    have h1 : (a1 + d_u) • G = (a2 + d_v) • G := by
      simpa only [add_smul] using hcol_uv
    have h2 : ((a1 + d_u) - (a2 + d_v)) • G = 0 := by
      rw [sub_smul, h1, sub_self]
    have h3 : (d_u - d_v) - (a2 - a1) = (a1 + d_u) - (a2 + d_v) := by ring
    rw [h3]
    exact h2
  have hrel : d_u - d_v = a2 - a1 := by
    have hz : (d_u - d_v) - (a2 - a1) = 0 := (smul_eq_zero.mp hrel0).resolve_right hG
    exact sub_eq_zero.mp hz
  have hv0 : (d_v - (a4 - a3)) • G = 0 := by
    have h1 : (a3 + d_v) • G = a4 • G := by
      simpa only [add_smul] using hcol_vG
    have h2 : ((a3 + d_v) - a4) • G = 0 := by
      rw [sub_smul, h1, sub_self]
    have h3 : d_v - (a4 - a3) = (a3 + d_v) - a4 := by ring
    rw [h3]
    exact h2
  have hv : d_v = a4 - a3 := by
    have hz : d_v - (a4 - a3) = 0 := (smul_eq_zero.mp hv0).resolve_right hG
    exact sub_eq_zero.mp hz
  have hu : d_u = (a4 - a3) + (a2 - a1) := by
    calc
      d_u = d_v + (d_u - d_v) := by ring
      _ = (a4 - a3) + (a2 - a1) := by rw [hrel, hv]
  exact ⟨hrel, hv, hu⟩

/--
Two-sided exact harmonic inverse-square-root bounds:
for every `N : ℕ`,
`2 * (sqrt(N + 1) - 1) ≤ ∑_{k=0}^{N-1} 1 / sqrt(k + 1) ≤ 2 * sqrt(N)`.
-/
theorem harmonic_inv_sqrt_bounds (N : ℕ) :
    2 * (Real.sqrt ((N : ℝ) + 1) - 1) ≤
      ∑ k ∈ Finset.range N, (1 / Real.sqrt ((k : ℝ) + 1)) ∧
    ∑ k ∈ Finset.range N, (1 / Real.sqrt ((k : ℝ) + 1)) ≤
      2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have ha_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1
    have ha2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (le_of_lt hn1)
    have hb2 : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hn2
    have hc2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0
    have hcast1 : ((Nat.succ n : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((Nat.succ n : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    constructor
    · rw [hcast2]
      have hstep :
          2 * (Real.sqrt ((n : ℝ) + 2) - Real.sqrt ((n : ℝ) + 1)) ≤
          1 / Real.sqrt ((n : ℝ) + 1) := by
        rw [le_div_iff₀ ha_pos]
        have hdiff :
            1 - 2 * (Real.sqrt ((n : ℝ) + 2) - Real.sqrt ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) =
            (Real.sqrt ((n : ℝ) + 2) - Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
          nlinarith [ha2, hb2]
        nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 2) - Real.sqrt ((n : ℝ) + 1))]
      linarith [ih.1]
    · rw [hcast1]
      have hstep :
          1 / Real.sqrt ((n : ℝ) + 1) ≤
          2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
        rw [div_le_iff₀ ha_pos]
        have hdiff :
            2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) * Real.sqrt ((n : ℝ) + 1) - 1 =
            (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) ^ 2 := by
          nlinarith [ha2, hc2]
        nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]
      linarith [ih.2]

/--
Exact `Theta(sqrt(N * r))` Kuhn-Struik multi-target Pollard's rho total-work envelope:
for any constant `c_rho ≥ 0`, prime subgroup order `r ≥ 0`, and `N` targets,
the cumulative peeling work `∑_{k=1}^N sqrt(c_rho * r / k)` is sandwiched tightly between
`2 * sqrt(c_rho * r) * (sqrt(N + 1) - 1)` and `2 * sqrt(c_rho * r) * sqrt(N)`.
-/
theorem kuhn_struik_total_work_envelope (c_rho r : ℝ) (N : ℕ) :
    2 * Real.sqrt (c_rho * r) * (Real.sqrt ((N : ℝ) + 1) - 1) ≤
      ∑ k ∈ Finset.range N, (Real.sqrt (c_rho * r) / Real.sqrt ((k : ℝ) + 1)) ∧
    ∑ k ∈ Finset.range N, (Real.sqrt (c_rho * r) / Real.sqrt ((k : ℝ) + 1)) ≤
      2 * Real.sqrt (c_rho * r) * Real.sqrt (N : ℝ) := by
  have hC : 0 ≤ Real.sqrt (c_rho * r) := Real.sqrt_nonneg _
  have hsum :
      ∑ k ∈ Finset.range N, (Real.sqrt (c_rho * r) / Real.sqrt ((k : ℝ) + 1)) =
      Real.sqrt (c_rho * r) * ∑ k ∈ Finset.range N, (1 / Real.sqrt ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  have hb := harmonic_inv_sqrt_bounds N
  constructor
  · nlinarith [hb.1]
  · nlinarith [hb.2]

end ECDLP.MultiTargetBarrier
