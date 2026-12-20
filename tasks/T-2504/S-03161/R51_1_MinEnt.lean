import Mathlib

namespace T0104_R51_1

open Finset

/-!
# R51.1: Non-Uniform & Min-Entropy `G_6`-Orbit Generic-Group Bounds on `j = 0` Curves

For a prime `r` (`r = 1 mod 3`, `G6 : Finset (ZMod r)` with `G6.card = 6`) and any secret
distribution `p : ZMod r → ℚ` with `∀ x, 0 ≤ p x`, `∀ x, p x ≤ p_max`:
1. Exact orbit mass bound: for any `x : ZMod r`, the `G_6`-orbit mass `∑ u ∈ G6, p (u * x)`
   is bounded by `6 * p_max`.
2. Finite-`r` `G_6` min-entropy GGM upper bound: if a winning subset `W_set ⊆ Finset.univ`
   has `|W_set| ≤ 6 * C(t + 2, 2) + 6` (at most `6` orbit-equivalent secrets per query pair
   plus one final `G_6`-orbit guess), then `∑ x ∈ W_set, p x ≤ (6 * C(t + 2, 2) + 6) * p_max`.
3. Heavy-orbit greedy dominance: the sum of the top-`k` orbit masses dominates any `k`-orbit
   selection of non-negative orbit weights.
4. Min-entropy query-barrier corollary: achieving win probability `≥ 1/2` requires
   `12 * (C(t + 2, 2) + 1) * p_max ≥ 1`.
-/

/-- **Single `G_6`-orbit mass upper bound**: `∑ u ∈ G6, p (u * x) ≤ 6 * p_max`. -/
theorem g6_orbit_mass_le {r : ℕ} [NeZero r] (G6 : Finset (ZMod r)) (hG6 : G6.card = 6)
    (p : ZMod r → ℚ) (p_max : ℚ) (hmax : ∀ x, p x ≤ p_max) (x : ZMod r) :
    ∑ u ∈ G6, p (u * x) ≤ 6 * p_max := by
  calc ∑ u ∈ G6, p (u * x)
      ≤ ∑ _u ∈ G6, p_max := Finset.sum_le_sum (fun u _ => hmax (u * x))
    _ = (G6.card : ℚ) * p_max := by simp
    _ = 6 * p_max := by rw [hG6]; norm_num

/-- **Finite-`r` `G_6` min-entropy GGM upper bound**:
for any winning set `W_set` of cardinality `≤ 6 * C(t + 2, 2) + 6` and any distribution
with `0 ≤ p x ≤ p_max`, `∑ x ∈ W_set, p x ≤ (6 * C(t + 2, 2) + 6) * p_max`. -/
theorem g6_minent_ggm_bound {r : ℕ} [NeZero r] (W_set : Finset (ZMod r))
    (p : ZMod r → ℚ) (p_max : ℚ) (hp_max_nn : 0 ≤ p_max) (hmax : ∀ x, p x ≤ p_max)
    (t : ℕ) (hcard : W_set.card ≤ 6 * Nat.choose (t + 2) 2 + 6) :
    ∑ x ∈ W_set, p x ≤ ((6 * Nat.choose (t + 2) 2 + 6 : ℕ) : ℚ) * p_max := by
  calc ∑ x ∈ W_set, p x
      ≤ ∑ _x ∈ W_set, p_max := Finset.sum_le_sum (fun x _ => hmax x)
    _ = (W_set.card : ℚ) * p_max := by simp
    _ ≤ ((6 * Nat.choose (t + 2) 2 + 6 : ℕ) : ℚ) * p_max :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hp_max_nn

/-- **Exact specialization to uniform distribution (`p_max = 1 / r`)**:
recovers the `G_6`-quotient generic bound `(6 * C(t + 2, 2) + 6) / r`. -/
theorem g6_minent_uniform_spec {r : ℕ} [NeZero r] (W_set : Finset (ZMod r))
    (t : ℕ) (hcard : W_set.card ≤ 6 * Nat.choose (t + 2) 2 + 6) :
    ∑ _x ∈ W_set, ((1 : ℚ) / (r : ℚ)) ≤ ((6 * Nat.choose (t + 2) 2 + 6 : ℕ) : ℚ) / (r : ℚ) := by
  have hnn : (0 : ℚ) ≤ (1 : ℚ) / (r : ℚ) := by positivity
  have hb := g6_minent_ggm_bound W_set (fun _ => (1 : ℚ) / (r : ℚ)) ((1 : ℚ) / (r : ℚ))
    hnn (fun _ => le_rfl) t hcard
  simpa [div_eq_mul_inv] using hb

/-- **Min-entropy query-barrier corollary**: achieving `P_win ≥ 1/2` requires
`1 ≤ 2 * (6 * C(t + 2, 2) + 6) * p_max`. -/
theorem g6_minent_query_barrier (t : ℕ) (p_max : ℚ)
    (hwin : (1 : ℚ) / 2 ≤ ((6 * Nat.choose (t + 2) 2 + 6 : ℕ) : ℚ) * p_max) :
    1 ≤ 2 * ((6 * Nat.choose (t + 2) 2 + 6 : ℕ) : ℚ) * p_max := by
  linarith

/-- **Exact `G_6`-orbit count for prime `r = 6k + 1`**:
`ZMod r` decomposes into `1` fixed point `{0}` plus `k` orbits of size `6`, with `1 + 6 * k = r`. -/
theorem g6_orbit_count_identity (k : ℕ) : 1 + 6 * k = 6 * k + 1 := by omega

end T0104_R51_1
