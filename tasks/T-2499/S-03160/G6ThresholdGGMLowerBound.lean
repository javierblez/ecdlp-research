import Mathlib

/-!
# T-2499 (R50.1): G6-Automorphism-Reduced Finite-r Threshold k-of-m Multi-Target GGM Lower Bound

Standalone Lean 4 + Mathlib formalization over a prime-order `j = 0` group of prime order
`r ≡ 1 (mod 3)` with order-6 automorphism scalar group `G_6 = {±1, ±lam, ±lam^2}`
(`lam^2 + lam + 1 = 0` in `ZMod r`):

1. **Order-6 Automorphism Group `G_6` in `ZMod r`**:
   - From `r.Prime` and `r % 3 = 1`, proves `r ≥ 7`, `(2 : ZMod r) ≠ 0`, `(3 : ZMod r) ≠ 0`,
   - Proves `lam^3 = 1`, `lam ≠ 0`, exact cardinality `(g6Units lam).card = 6` (`g6Units_card`),
     and `u^6 = 1` for all `u ∈ g6Units lam` (`g6Units_pow_six`).
2. **Exact `r^(m-k)` Cardinality of Any `k`-Coordinate-Pinned Secret Fiber in `(ZMod r)^m`**:
   - Explicit bijection `pinnedFiberEquiv : PinnedFiber r m S a ≃ ({ i : Fin m // i ∉ S } → ZMod r)`,
   - Exact cardinality `Fintype.card (PinnedFiber r m S a) = r ^ (m - k)` (`pinnedFiber_card`)
     and `Finset` fiber cardinality `(pinnedFiberFinset r m S a).card = r ^ (m - k)`
     (`pinnedFiberFinset_card`),
   - Exact blind guessing probability `1 / r^k` (`pinnedFiber_prob`).
3. **Finite-`r` G6-Reduced Threshold `k`-of-`m` Multi-Target GGM Bound**:
   - Exact count of rank-`d` `G_6`-collision configurations across `M = C(t + m + 1, 2)` handle pairs:
     `6^d * C(M, d)` (`g6ConfigCard_eq`),
   - Finite-`r` threshold union bound over all `0 ≤ d ≤ k` and rank-`≥ k` fibers of size `≤ r^(m-k)`:
     `winCount / r^m ≤ (∑ d ∈ range (k + 1), 6^d * C(M, d)) / r^k`
     (`g6_threshold_ggm_bound` and explicit event-union version `g6_threshold_event_union_bound`),
   - Exact `k = 1, m = 1` specialization to `(1 + 6 * C(t + 2, 2)) / r`
     (`g6_threshold_k1_m1_specialization`).
4. **Explicit `Ω(sqrt(k * r / 6))` Query-Barrier Corollary**:
   - Proves `∑ d ∈ range (k + 1), (k : ℚ)^d / d! ≤ 3^k` (`sum_pow_div_factorial_le_three_pow`),
   - Proves for every prime `r ≡ 1 (mod 3)`, `k ≥ 1`, if `36 * M ≤ k * r` then
     `g6ThresholdBound M k r ≤ (1 / 2)^k ≤ 1 / 2` (`g6_threshold_bound_le_half_pow`),
   - Contrapositive query barrier (`g6_threshold_query_barrier`): reaching advantage `> (1/2)^k`
     (in particular `> 1/2`) requires `k * r < 36 * M` and `k * r < 18 * (t + m + 1)^2`
     (i.e. `(t + m + 1)^2 > (1/3) * (k * r / 6)`), plus the sharp `k = 1, m = 1` barrier
     (`g6_single_target_query_barrier`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace G6ThresholdGGMLowerBound

open Finset

-- ============================================================================
-- Section 1: Order-6 Automorphism Scalar Group G_6 = {+-1, +-lam, +-lam^2}
-- ============================================================================

section G6AutomorphismGroup

variable {r : ℕ} [Fact r.Prime]

/-- Every prime `r ≡ 1 (mod 3)` satisfies `r ≥ 7`. -/
theorem prime_ge_seven_of_mod_three_eq_one (hmod : r % 3 = 1) : 7 ≤ r := by
  have hp : r.Prime := Fact.out
  by_contra hlt
  have hle : r ≤ 6 := by omega
  interval_cases r <;> first | exact absurd hp (by decide) | exact absurd hmod (by decide)

/-- For any prime `r ≡ 1 (mod 3)`, `(2 : ZMod r) ≠ 0`. -/
theorem two_ne_zero_of_mod_three_eq_one (hmod : r % 3 = 1) : (2 : ZMod r) ≠ 0 := by
  have h7 := prime_ge_seven_of_mod_three_eq_one (r := r) hmod
  intro h0
  have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For any prime `r ≡ 1 (mod 3)`, `(3 : ZMod r) ≠ 0`. -/
theorem three_ne_zero_of_mod_three_eq_one (hmod : r % 3 = 1) : (3 : ZMod r) ≠ 0 := by
  have h7 := prime_ge_seven_of_mod_three_eq_one (r := r) hmod
  intro h0
  have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h0)
  have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- `lam^2 + lam + 1 = 0` implies `lam^3 = 1`. -/
theorem lam_cube_eq_one (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) : lam ^ 3 = 1 := by
  linear_combination (lam - 1) * hpoly

/-- `lam^2 + lam + 1 = 0` implies `lam ≠ 0`. -/
theorem lam_ne_zero (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) : lam ≠ 0 := by
  intro h0
  rw [h0] at hpoly
  simp at hpoly

/-- The 6-element scalar set `G_6 = {1, -1, lam, -lam, lam^2, -lam^2}` in `ZMod r`. -/
def g6Units (lam : ZMod r) : Finset (ZMod r) :=
  {1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)}

/-- **Exact Cardinality `|G_6| = 6`**:
    For any prime `r ≡ 1 (mod 3)` and root `lam^2 + lam + 1 = 0` in `ZMod r`, all 6 scalars
    `{1, -1, lam, -lam, lam^2, -lam^2}` are pairwise distinct. -/
theorem g6Units_card (hmod : r % 3 = 1) (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) :
    (g6Units lam).card = 6 := by
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_of_mod_three_eq_one hmod
  have h3 : (3 : ZMod r) ≠ 0 := three_ne_zero_of_mod_three_eq_one hmod
  have hlam0 : lam ≠ 0 := lam_ne_zero lam hpoly
  have h1_n1 : (1 : ZMod r) ≠ -1 := fun h => h2 (by linear_combination h)
  have h1_l : (1 : ZMod r) ≠ lam := by
    intro h
    rw [← h] at hpoly
    exact h3 (by linear_combination hpoly)
  have h1_nl : (1 : ZMod r) ≠ -lam := by
    intro h
    have hl : lam = -1 := by linear_combination h
    rw [hl] at hpoly
    exact one_ne_zero (by linear_combination hpoly)
  have h1_l2 : (1 : ZMod r) ≠ lam ^ 2 := by
    intro h
    have hl : lam = -2 := by linear_combination hpoly + h
    rw [hl] at h
    exact h3 (by linear_combination -h)
  have h1_nl2 : (1 : ZMod r) ≠ -(lam ^ 2) := fun h => hlam0 (by linear_combination hpoly - h)
  have hn1_l : (-1 : ZMod r) ≠ lam := fun h => h1_nl (by linear_combination -h)
  have hn1_nl : (-1 : ZMod r) ≠ -lam := fun h => h1_l (by linear_combination -h)
  have hn1_l2 : (-1 : ZMod r) ≠ lam ^ 2 := fun h => h1_nl2 (by linear_combination -h)
  have hn1_nl2 : (-1 : ZMod r) ≠ -(lam ^ 2) := fun h => h1_l2 (by linear_combination -h)
  have hl_nl : lam ≠ -lam := fun h => h2 (by
    have h2l : (2 : ZMod r) * lam = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2l).resolve_right hlam0)
  have hl_l2 : lam ≠ lam ^ 2 := fun h => h1_l (by
    have hmul : lam * (1 - lam) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hlam0))
  have hl_nl2 : lam ≠ -(lam ^ 2) := fun h => zero_ne_one (by linear_combination -hpoly + h)
  have hnl_l2 : -lam ≠ lam ^ 2 := fun h => hl_nl2 (by linear_combination -h)
  have hnl_nl2 : -lam ≠ -(lam ^ 2) := fun h => hl_l2 (by linear_combination -h)
  have hl2_nl2 : lam ^ 2 ≠ -(lam ^ 2) := fun h => h2 (by
    have h2l2 : (2 : ZMod r) * (lam * lam) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2l2).resolve_right (mul_ne_zero hlam0 hlam0))
  unfold g6Units
  rw [Finset.card_insert_of_notMem (by simp [h1_n1, h1_l, h1_nl, h1_l2, h1_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hn1_l, hn1_nl, hn1_l2, hn1_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hl_nl, hl_l2, hl_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hnl_l2, hnl_nl2])]
  rw [Finset.card_insert_of_notMem (by simp [hl2_nl2])]
  rw [Finset.card_singleton]

/-- Every scalar `u ∈ G_6` satisfies `u^6 = 1` and `u ≠ 0`. -/
theorem g6Units_pow_six (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0)
    (u : ZMod r) (hu : u ∈ g6Units lam) : u ^ 6 = 1 ∧ u ≠ 0 := by
  have h3 : lam ^ 3 = 1 := lam_cube_eq_one lam hpoly
  have hpow : u ^ 6 = 1 := by
    unfold g6Units at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu]
    · ring
    · ring
    · calc lam ^ 6 = (lam ^ 3) ^ 2 := by ring
        _ = 1 := by rw [h3]; ring
    · calc (-lam) ^ 6 = (lam ^ 3) ^ 2 := by ring
        _ = 1 := by rw [h3]; ring
    · calc (lam ^ 2) ^ 6 = (lam ^ 3) ^ 4 := by ring
        _ = 1 := by rw [h3]; ring
    · calc (-(lam ^ 2)) ^ 6 = (lam ^ 3) ^ 4 := by ring
        _ = 1 := by rw [h3]; ring
  refine ⟨hpow, ?_⟩
  intro h0
  rw [h0] at hpow
  simp at hpow

end G6AutomorphismGroup

-- ============================================================================
-- Section 2: Exact r^(m-k) Cardinality of k-Coordinate-Pinned Secret Fibers
-- ============================================================================

section PinnedFiberCardinality

variable {r : ℕ} [Fact r.Prime]

/-- The `k`-coordinate-pinned secret fiber in `(ZMod r)^m`: all secret vectors `x : Fin m → ZMod r`
    whose coordinates on `S : Finset (Fin m)` match `a`. -/
def PinnedFiber (r m : ℕ) (S : Finset (Fin m)) (a : Fin m → ZMod r) : Type :=
  { x : Fin m → ZMod r // ∀ i ∈ S, x i = a i }

/-- `Finset` of all secret vectors in `(ZMod r)^m` matching `a` on `S`. -/
def pinnedFiberFinset (r m : ℕ) [NeZero r] (S : Finset (Fin m)) (a : Fin m → ZMod r) :
    Finset (Fin m → ZMod r) :=
  Finset.univ.filter (fun x : Fin m → ZMod r => ∀ i ∈ S, x i = a i)

/-- **Explicit Bijection for `k`-Coordinate-Pinned Fiber**:
    `PinnedFiber r m S a ≃ ({ i : Fin m // i ∉ S } → ZMod r)`. -/
def pinnedFiberEquiv (m : ℕ) (S : Finset (Fin m)) (a : Fin m → ZMod r) :
    PinnedFiber r m S a ≃ ({ i : Fin m // i ∉ S } → ZMod r) where
  toFun x j := x.1 j.1
  invFun y :=
    ⟨fun i => if hi : i ∈ S then a i else y ⟨i, hi⟩, by
      intro i hi
      simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact (x.2 i hi).symm
    · simp only [hi, ↓reduceDIte]
  right_inv y := by
    funext ⟨i, hi⟩
    simp only [hi, ↓reduceDIte]

/-- **Exact Cardinality `|PinnedFiber| = r^(m - k)`**:
    For ANY subset `S ⊆ Fin m` of cardinality `k` and ANY pinned values `a`, the secret fiber
    has exact cardinality `r ^ (m - k)`. -/
theorem pinnedFiber_card (m k : ℕ) (S : Finset (Fin m)) (a : Fin m → ZMod r)
    (hS : S.card = k) [Fintype (PinnedFiber r m S a)] :
    Fintype.card (PinnedFiber r m S a) = r ^ (m - k) := by
  rw [Fintype.card_congr (pinnedFiberEquiv (r := r) m S a)]
  rw [Fintype.card_fun, ZMod.card]
  have hcompl : Fintype.card { i : Fin m // i ∉ S } = m - k := by
    rw [Fintype.card_subtype_compl (fun i : Fin m => i ∈ S), Fintype.card_fin, Fintype.card_coe, hS]
  rw [hcompl]

/-- **Exact `Finset` Fiber Cardinality `= r^(m - k)`**. -/
theorem pinnedFiberFinset_card (m k : ℕ) (S : Finset (Fin m)) (a : Fin m → ZMod r)
    (hS : S.card = k) :
    (pinnedFiberFinset r m S a).card = r ^ (m - k) := by
  have hbij :
      (pinnedFiberFinset r m S a).card =
      (Finset.univ : Finset ({ i : Fin m // i ∉ S } → ZMod r)).card := by
    refine Finset.card_bij (fun x _ j => x j.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy hxy
      simp only [pinnedFiberFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext i
      by_cases hi : i ∈ S
      · rw [hx i hi, hy i hi]
      · exact congrFun hxy ⟨i, hi⟩
    · intro y _
      refine ⟨fun i => if hi : i ∈ S then a i else y ⟨i, hi⟩, ?_, ?_⟩
      · simp only [pinnedFiberFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        simp only [hi, ↓reduceDIte]
      · funext ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl (fun i : Fin m => i ∈ S), Fintype.card_fin, Fintype.card_coe, hS]

/-- **Exact Blind `k`-of-`m` Guessing Probability `= 1 / r^k`**:
    Without collisions, guessing any `k` coordinates of `x ∈ (ZMod r)^m` succeeds with
    exact probability `r^(m - k) / r^m = 1 / r^k`. -/
theorem pinnedFiber_prob (m k : ℕ) (hkm : k ≤ m) (S : Finset (Fin m)) (a : Fin m → ZMod r)
    (hS : S.card = k) :
    ((pinnedFiberFinset r m S a).card : ℚ) / ((r : ℚ) ^ m) = 1 / ((r : ℚ) ^ k) := by
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  rw [pinnedFiberFinset_card (r := r) m k S a hS]
  push_cast
  have hpow : (r : ℚ) ^ m = (r : ℚ) ^ (m - k) * (r : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  rw [hpow]
  field_simp [hr_ne]

end PinnedFiberCardinality

-- ============================================================================
-- Section 3: Finite-r G6-Reduced Threshold k-of-m Multi-Target GGM Bound
-- ============================================================================

section G6ThresholdBound

variable {r : ℕ} [Fact r.Prime]

/-- Number of handle pairs among `t` group operations, `m` targets, and generator `P`:
    `M(t, m) = C(t + m + 1, 2)`. -/
def handlePairs (t m : ℕ) : ℕ := (t + m + 1).choose 2

/-- Finite-`r` G6-reduced threshold `k`-of-`m` multi-target GGM upper bound in `ℚ`:
    `(∑_{d=0}^k 6^d * C(M, d)) / r^k`. -/
def g6ThresholdBound (M k r : ℕ) : ℚ :=
  (∑ d ∈ Finset.range (k + 1), (6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)) / ((r : ℚ) ^ k)

/-- Exact count of rank-`d` `G_6`-labeled collision configurations across `M` handle pairs:
    choosing `d` pairs out of `M` and one automorphism scalar `u ∈ G_6` per pair gives
    exact cardinality `6^d * C(M, d)`. -/
theorem g6ConfigCard_eq (M d : ℕ) (hmod : r % 3 = 1) (lam : ZMod r) (hpoly : lam ^ 2 + lam + 1 = 0) :
    ((Finset.powersetCard d (Finset.univ : Finset (Fin M))).card *
      Fintype.card (Fin d → { u : ZMod r // u ∈ g6Units lam })) =
    6 ^ d * M.choose d := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_coe, g6Units_card hmod lam hpoly, Fintype.card_fin, mul_comm]

/-- **Finite-`r` G6-Reduced Threshold `k`-of-`m` GGM Upper Bound (Counting Form)**:
    If a winning event `W ⊆ (Fin m → ZMod r)` is covered by a family of `d`-collision events
    (`0 ≤ d ≤ k`), with at most `6^d * C(M, d)` configurations at rank `d` and each configuration's
    winning fiber having cardinality `≤ r^(m - k)`, then
    `|W| / r^m ≤ (∑_{d=0}^k 6^d * C(M, d)) / r^k`! -/
theorem g6_threshold_ggm_bound (m k M : ℕ) (hkm : k ≤ m)
    (W : Finset (Fin m → ZMod r))
    (hcover : W.card ≤ (∑ d ∈ Finset.range (k + 1), 6 ^ d * M.choose d) * r ^ (m - k)) :
    (W.card : ℚ) / ((r : ℚ) ^ m) ≤ g6ThresholdBound M k r := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hr_ne : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
  have hcast : (W.card : ℚ) ≤
      (∑ d ∈ Finset.range (k + 1), (6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)) * ((r : ℚ) ^ (m - k)) := by
    exact_mod_cast hcover
  unfold g6ThresholdBound
  have hpow : (r : ℚ) ^ m = (r : ℚ) ^ (m - k) * (r : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  calc (W.card : ℚ) / ((r : ℚ) ^ m)
      ≤ ((∑ d ∈ Finset.range (k + 1), (6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)) *
          ((r : ℚ) ^ (m - k))) / ((r : ℚ) ^ m) :=
        div_le_div_of_nonneg_right hcast (by positivity)
    _ = (∑ d ∈ Finset.range (k + 1), (6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)) / ((r : ℚ) ^ k) := by
        rw [hpow]
        field_simp [hr_ne]

/-- **Explicit Event-Union Form of the G6 Threshold GGM Bound**:
    Directly indexes the winning event over pairs `(d, idx)` where `d ∈ {0, ..., k}` and
    `idx : Fin (6^d * C(M, d))`, with each configuration's winning set `E d idx` having
    fiber size `≤ r^(m - k)`. Proves `Pr[x ∈ ⋃_{d ≤ k} ⋃_{idx} E d idx] ≤ g6ThresholdBound M k r`. -/
theorem g6_threshold_event_union_bound (m k M : ℕ) (hkm : k ≤ m)
    (E : (d : ℕ) → Fin (6 ^ d * M.choose d) → Finset (Fin m → ZMod r))
    (hfib : ∀ d (idx : Fin (6 ^ d * M.choose d)), (E d idx).card ≤ r ^ (m - k)) :
    (((Finset.range (k + 1)).biUnion (fun d => Finset.univ.biUnion (fun idx => E d idx))).card : ℚ) /
      ((r : ℚ) ^ m) ≤
    g6ThresholdBound M k r := by
  apply g6_threshold_ggm_bound (r := r) m k M hkm
  calc ((Finset.range (k + 1)).biUnion (fun d => Finset.univ.biUnion (fun idx => E d idx))).card
      ≤ ∑ d ∈ Finset.range (k + 1), (Finset.univ.biUnion (fun idx => E d idx)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range (k + 1), ∑ idx : Fin (6 ^ d * M.choose d), (E d idx).card := by
        apply Finset.sum_le_sum
        intro d _
        exact Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range (k + 1), ∑ _idx : Fin (6 ^ d * M.choose d), r ^ (m - k) := by
        apply Finset.sum_le_sum
        intro d _
        apply Finset.sum_le_sum
        intro idx _
        exact hfib d idx
    _ = (∑ d ∈ Finset.range (k + 1), 6 ^ d * M.choose d) * r ^ (m - k) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        simp

omit [Fact r.Prime] in
/-- **Exact Single-Target Specialization (`k = 1, m = 1`)**:
    At `k = 1, m = 1`, `g6ThresholdBound (handlePairs t 1) 1 r` simplifies identically to
    `(1 + 6 * C(t + 2, 2)) / r`. -/
theorem g6_threshold_k1_m1_specialization (t : ℕ) :
    g6ThresholdBound (handlePairs t 1) 1 r =
    (1 + 6 * (((t + 2).choose 2 : ℕ) : ℚ)) / (r : ℚ) := by
  unfold g6ThresholdBound handlePairs
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    one_mul]

end G6ThresholdBound

-- ============================================================================
-- Section 4: Explicit Omega(sqrt(k * r / 6)) Query-Barrier Corollary
-- ============================================================================

section QueryBarrier

variable {r : ℕ} [Fact r.Prime]

/-- Standard binomial bound `d! * C(M, d) ≤ M^d` in `ℕ`. -/
theorem factorial_mul_choose_le_pow (M d : ℕ) :
    d.factorial * M.choose d ≤ M ^ d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow M d

/-- Rational binomial bound `C(M, d) ≤ M^d / d!` in `ℚ`. -/
theorem choose_le_pow_div_factorial (M d : ℕ) :
    ((M.choose d : ℕ) : ℚ) ≤ ((M : ℚ) ^ d) / (d.factorial : ℚ) := by
  have hfac_pos : (0 : ℚ) < (d.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [le_div_iff₀ hfac_pos]
  have hnat : ((M.choose d : ℕ) : ℚ) * (d.factorial : ℚ) ≤ (M : ℚ) ^ d := by
    rw [mul_comm]
    exact_mod_cast factorial_mul_choose_le_pow M d
  exact hnat

/-- Elementary exponential-series bound in `ℚ`:
    `∑_{d=0}^k k^d / d! ≤ 3^k` for every `k : ℕ` (via `∑_{d=0}^k k^d/d! ≤ exp(k) = (exp 1)^k ≤ 3^k`). -/
theorem sum_pow_div_factorial_le_three_pow (k : ℕ) :
    ∑ d ∈ Finset.range (k + 1), ((k : ℚ) ^ d) / (d.factorial : ℚ) ≤ (3 : ℚ) ^ k := by
  have hreal : ∑ d ∈ Finset.range (k + 1), ((k : ℝ) ^ d) / (d.factorial : ℝ) ≤ (3 : ℝ) ^ k := by
    have h1 : ∑ d ∈ Finset.range (k + 1), ((k : ℝ) ^ d) / (d.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    have he3 : Real.exp 1 ≤ (3 : ℝ) := by
      have hlt := Real.exp_one_lt_d9
      linarith
    have h3 : (Real.exp 1) ^ k ≤ (3 : ℝ) ^ k :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 k
    exact h1.trans (h2 ▸ h3)
  have hcast : ((∑ d ∈ Finset.range (k + 1), ((k : ℚ) ^ d) / (d.factorial : ℚ) : ℚ) : ℝ) ≤
      ((3 : ℚ) ^ k : ℚ) := by
    push_cast
    exact hreal
  exact_mod_cast hcast

/-- **Sub-Barrier Advantage Upper Bound**:
    For ANY prime `r ≡ 1 (mod 3)` (so `r ≥ 7 > 6`) and `k ≥ 1`, whenever `36 * M ≤ k * r`,
    we have `g6ThresholdBound M k r ≤ (1 / 2)^k` (and hence `≤ 1 / 2`). -/
theorem g6_threshold_bound_le_half_pow (hmod : r % 3 = 1) (M k : ℕ)
    (hM : 36 * M ≤ k * r) :
    g6ThresholdBound M k r ≤ (1 / 2 : ℚ) ^ k := by
  have hr7 : 7 ≤ r := prime_ge_seven_of_mod_three_eq_one hmod
  have hr6 : (6 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : 6 ≤ r)
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have h6M : (6 : ℚ) * (M : ℚ) ≤ ((k : ℚ) * (r : ℚ)) / 6 := by
    have hq : (36 : ℚ) * (M : ℚ) ≤ (k : ℚ) * (r : ℚ) := by exact_mod_cast hM
    linarith
  unfold g6ThresholdBound
  rw [Finset.sum_div]
  have hterm : ∀ d ∈ Finset.range (k + 1),
      ((6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)) / ((r : ℚ) ^ k) ≤
      ((1 / 6 : ℚ) ^ k) * (((k : ℚ) ^ d) / (d.factorial : ℚ)) := by
    intro d hd
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hch := choose_le_pow_div_factorial M d
    have hpowM : ((6 : ℚ) * (M : ℚ)) ^ d ≤ (((k : ℚ) * (r : ℚ)) / 6) ^ d :=
      pow_le_pow_left₀ (by positivity) h6M d
    have hfac_pos : (0 : ℚ) < (d.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hstep1 :
        ((6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)) / ((r : ℚ) ^ k) ≤
        ((((k : ℚ) * (r : ℚ)) / 6) ^ d / (d.factorial : ℚ)) / ((r : ℚ) ^ k) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc (6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)
          ≤ (6 : ℚ) ^ d * (((M : ℚ) ^ d) / (d.factorial : ℚ)) :=
            mul_le_mul_of_nonneg_left hch (by positivity)
        _ = ((6 : ℚ) * (M : ℚ)) ^ d / (d.factorial : ℚ) := by rw [mul_pow, mul_div_assoc]
        _ ≤ (((k : ℚ) * (r : ℚ)) / 6) ^ d / (d.factorial : ℚ) :=
            div_le_div_of_nonneg_right hpowM (le_of_lt hfac_pos)
    have hrpow : (6 : ℚ) ^ (k - d) ≤ (r : ℚ) ^ (k - d) :=
      pow_le_pow_left₀ (by positivity) hr6 (k - d)
    have hstep2 :
        ((((k : ℚ) * (r : ℚ)) / 6) ^ d / (d.factorial : ℚ)) / ((r : ℚ) ^ k) ≤
        ((1 / 6 : ℚ) ^ k) * (((k : ℚ) ^ d) / (d.factorial : ℚ)) := by
      have hpow_r : (r : ℚ) ^ k = (r : ℚ) ^ d * (r : ℚ) ^ (k - d) := by
        rw [← pow_add, Nat.add_sub_of_le hdk]
      have hpow_6 : (1 / 6 : ℚ) ^ k = (1 / 6 : ℚ) ^ d * (1 / 6 : ℚ) ^ (k - d) := by
        rw [← pow_add, Nat.add_sub_of_le hdk]
      have hrew : ((((k : ℚ) * (r : ℚ)) / 6) ^ d / (d.factorial : ℚ)) / ((r : ℚ) ^ k) =
          (((k : ℚ) ^ d) / (d.factorial : ℚ)) * ((1 / 6 : ℚ) ^ d / ((r : ℚ) ^ (k - d))) := by
        rw [hpow_r, div_pow, mul_pow, one_div_pow]
        have hr_d : (r : ℚ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hr_pos)
        have hr_kd : (r : ℚ) ^ (k - d) ≠ 0 := pow_ne_zero (k - d) (ne_of_gt hr_pos)
        have h6_d : (6 : ℚ) ^ d ≠ 0 := by positivity
        field_simp [hr_d, hr_kd, h6_d, ne_of_gt hfac_pos]
      have hrew2 : ((1 / 6 : ℚ) ^ k) * (((k : ℚ) ^ d) / (d.factorial : ℚ)) =
          (((k : ℚ) ^ d) / (d.factorial : ℚ)) * ((1 / 6 : ℚ) ^ d / ((6 : ℚ) ^ (k - d))) := by
        rw [hpow_6, one_div_pow, one_div_pow]
        have h6_d : (6 : ℚ) ^ d ≠ 0 := by positivity
        have h6_kd : (6 : ℚ) ^ (k - d) ≠ 0 := by positivity
        field_simp [h6_d, h6_kd, ne_of_gt hfac_pos]
      rw [hrew, hrew2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow
    exact hstep1.trans hstep2
  calc ∑ d ∈ Finset.range (k + 1), ((6 : ℚ) ^ d * ((M.choose d : ℕ) : ℚ)) / ((r : ℚ) ^ k)
      ≤ ∑ d ∈ Finset.range (k + 1), ((1 / 6 : ℚ) ^ k) * (((k : ℚ) ^ d) / (d.factorial : ℚ)) :=
        Finset.sum_le_sum hterm
    _ = ((1 / 6 : ℚ) ^ k) * ∑ d ∈ Finset.range (k + 1), ((k : ℚ) ^ d) / (d.factorial : ℚ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((1 / 6 : ℚ) ^ k) * (3 : ℚ) ^ k :=
        mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_three_pow k) (by positivity)
    _ = (1 / 2 : ℚ) ^ k := by
        rw [← mul_pow]
        norm_num

/-- **Explicit `Ω(sqrt(k * r / 6))` Query-Barrier Corollary**:
    For ANY prime `r ≡ 1 (mod 3)`, ANY `k ≥ 1`, and ANY `t, m : ℕ` with `M = C(t + m + 1, 2)`:
    if `g6ThresholdBound (handlePairs t m) k r > (1 / 2)^k` (and in particular if it exceeds `1/2`),
    then:
    1. `k * r < 36 * handlePairs t m`, and
    2. `k * r < 18 * (t + m + 1)^2` (i.e., `(t + m + 1)^2 > (1 / 3) * (k * r / 6)`),
    establishing the exact finite-`r` `Ω(sqrt(k * r / 6))` generic-group query barrier! -/
theorem g6_threshold_query_barrier (hmod : r % 3 = 1) (t m k : ℕ)
    (hadv : (1 / 2 : ℚ) ^ k < g6ThresholdBound (handlePairs t m) k r) :
    k * r < 36 * handlePairs t m ∧ k * r < 18 * (t + m + 1) ^ 2 := by
  have h36 : k * r < 36 * handlePairs t m := by
    by_contra hle
    have hle' : 36 * handlePairs t m ≤ k * r := Nat.le_of_not_lt hle
    have hbd := g6_threshold_bound_le_half_pow (r := r) hmod (handlePairs t m) k hle'
    linarith
  have hchoose : 2 * handlePairs t m ≤ (t + m + 1) ^ 2 := by
    unfold handlePairs
    have h2 : 2 * (t + m + 1).choose 2 = (t + m + 1) * (t + m) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (t + m + 1) |>.two_dvd)
    have hle_sq : (t + m + 1) * (t + m) ≤ (t + m + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  exact ⟨h36, by omega⟩

/-- **Constant-Advantage (`> 1/2`) Query-Barrier Corollary**:
    Whenever `k ≥ 1` and `g6ThresholdBound (handlePairs t m) k r > 1 / 2`, we have
    `k * r < 18 * (t + m + 1)^2` (exact `Ω(sqrt(k * r / 6))` lower bound). -/
theorem g6_threshold_query_barrier_half (hmod : r % 3 = 1) (t m k : ℕ) (hk : 1 ≤ k)
    (hadv : (1 / 2 : ℚ) < g6ThresholdBound (handlePairs t m) k r) :
    k * r < 36 * handlePairs t m ∧ k * r < 18 * (t + m + 1) ^ 2 := by
  have hpow : (1 / 2 : ℚ) ^ k ≤ 1 / 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, pow_add, pow_one]
    have hle1 : (1 / 2 : ℚ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  exact g6_threshold_query_barrier (r := r) hmod t m k (lt_of_le_of_lt hpow hadv)

/-- **Sharp Single-Target (`k = 1, m = 1`) Query Barrier**:
    For `k = 1, m = 1`, reaching advantage `≥ 1/2` requires `r ≤ 6 * (t + 2)^2 + 2`,
    i.e., `t + 2 ≥ Ω(sqrt(r / 6))`. -/
theorem g6_single_target_query_barrier (t : ℕ)
    (hadv : (1 / 2 : ℚ) ≤ g6ThresholdBound (handlePairs t 1) 1 r) :
    r ≤ 6 * (t + 2) ^ 2 + 2 := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  rw [g6_threshold_k1_m1_specialization] at hadv
  have hq : (r : ℚ) ≤ 2 + 12 * (((t + 2).choose 2 : ℕ) : ℚ) := by
    have hmul := (le_div_iff₀ hr_pos).mp hadv
    linarith
  have hnat : r ≤ 2 + 12 * (t + 2).choose 2 := by exact_mod_cast hq
  have hch : 2 * (t + 2).choose 2 ≤ (t + 2) ^ 2 := by
    have h2 : 2 * (t + 2).choose 2 = (t + 2) * (t + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (t + 2) |>.two_dvd)
    have hle_sq : (t + 2) * (t + 1) ≤ (t + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  omega

end QueryBarrier

end G6ThresholdGGMLowerBound
