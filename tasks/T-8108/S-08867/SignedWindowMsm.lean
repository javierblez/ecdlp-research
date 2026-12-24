import Mathlib.Tactic

/-!
# T-8108: Signed-window digit recoding and half-bucket folding for Pippenger MSM

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R351` proving:
1. `ECDLP.R351.H1`: for radix `W = 2 * H`, signed-digit recoding `d0 ↦ d0 - W`
   with `+1` carry into `d1` preserves both `d0 + d1 * W` and `d0 + d1 * W + d2 * W^2`
   identically, and maps `H ≤ d0 < 2 * H` into `[-H, 0)`.
2. `ECDLP.R351.signed_window_step`: general carry-in (`cin ∈ {0, 1}`) signed-window
   recoding step for any `H ≥ 1` and unsigned digit `0 ≤ d < 2 * H`, proving value
   preservation `d' + cout * (2 * H) = d + cin`, strict range `-H ≤ d' < H`,
   magnitude bound `|d'| ≤ H`, and `cout ∈ {0, 1}`.
3. `ECDLP.R351.half_bucket_negation_fold`: in any `AddCommGroup E`, a negative
   signed digit `d'` folds into the positive bucket `|d'| = -d'` via group negation:
   `d' • P = (-d') • (-P)`.
4. `ECDLP.R351.pippenger_running_sum_identity`: telescoping identity for Pippenger's
   running-sum bucket aggregation `∑_{k=0}^{H-1} ∑_{j=k}^{H-1} B_j = ∑_{j=0}^{H-1} (j+1) • B_j`.
-/

namespace ECDLP.R351

/-- **T-8108 target theorem `ECDLP.R351.H1`**:
For radix `W = 2 * H`, recoding `d0 ↦ d0 - W` with `+1` carry into `d1`:
1. preserves `d0 + d1 * W` identically,
2. preserves `d0 + d1 * W + d2 * W^2` identically,
3. maps `H ≤ d0 < 2 * H` into `[-H, 0)`. -/
theorem H1 (H d0 d1 d2 : ℤ) :
    let W : ℤ := 2 * H
    (d0 - W) + (d1 + 1) * W = d0 + d1 * W ∧
    (d0 - W) + (d1 + 1) * W + d2 * W ^ 2 = d0 + d1 * W + d2 * W ^ 2 ∧
    (H ≤ d0 → d0 < 2 * H → -H ≤ d0 - W ∧ d0 - W < 0) := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  intro hlo hhi
  constructor <;> linarith

/-- Carry-propagating signed-window recoding step:
for `H ≥ 1`, unsigned digit `0 ≤ d < 2 * H`, and carry-in `cin ∈ {0, 1}`,
putting `v = d + cin`, `d' = if v ≥ H then v - 2*H else v`, `cout = if v ≥ H then 1 else 0`
preserves `d' + cout * (2 * H) = d + cin`, maps `d'` into `[-H, H)` (hence `|d'| ≤ H`),
and produces `cout ∈ {0, 1}`. -/
theorem signed_window_step (H d cin : ℤ)
    (hH : 1 ≤ H)
    (hd_lo : 0 ≤ d) (hd_hi : d < 2 * H)
    (hcin : cin = 0 ∨ cin = 1) :
    let W : ℤ := 2 * H
    let v : ℤ := d + cin
    let d' : ℤ := if v ≥ H then v - W else v
    let cout : ℤ := if v ≥ H then 1 else 0
    d' + cout * W = d + cin ∧
    (-H ≤ d' ∧ d' < H) ∧
    |d'| ≤ H ∧
    (cout = 0 ∨ cout = 1) := by
  intro W v d' cout
  have hcin_lo : 0 ≤ cin := by rcases hcin with rfl | rfl <;> omega
  have hcin_hi : cin ≤ 1 := by rcases hcin with rfl | rfl <;> omega
  by_cases hge : v ≥ H
  · simp only [d', cout, hge, ↓reduceIte]
    refine ⟨by dsimp only [W, v]; ring, ⟨by dsimp only [W, v]; linarith, by dsimp only [W, v]; linarith⟩, ?_, by simp⟩
    rw [abs_le]
    dsimp only [W, v]
    constructor <;> linarith
  · simp only [d', cout, hge, ↓reduceIte]
    refine ⟨by dsimp only [W, v]; ring, ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩, ?_, by simp⟩
    rw [abs_le]
    dsimp only [v]
    constructor <;> linarith

/-- Elliptic-curve half-bucket folding: in any additive commutative group `E`,
accumulating `d' • P` with negative `d'` equals accumulating `(-d') • (-P)`
into the positive bucket `|d'| = -d'`. -/
theorem half_bucket_negation_fold {E : Type*} [AddCommGroup E] (d' : ℤ) (P : E) :
    d' • P = (-d') • (-P) := by
  rw [smul_neg, neg_smul, neg_neg]

/-- Pippenger running-sum bucket aggregation identity:
summing the suffix sums `S_k = ∑_{j=k}^{H-1} B_j` for `k = 0 .. H-1` equals
the weighted bucket sum `∑_{j=0}^{H-1} (j + 1) • B_j` in any `AddCommGroup E`. -/
theorem pippenger_running_sum_identity {E : Type*} [AddCommGroup E]
    (H : ℕ) (B : ℕ → E) :
    (∑ k ∈ Finset.range H, ∑ j ∈ Finset.Ico k H, B j) =
      ∑ j ∈ Finset.range H, (j + 1) • B j := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit :
        ∀ k ∈ Finset.range n,
          (∑ j ∈ Finset.Ico k (n + 1), B j) =
            (∑ j ∈ Finset.Ico k n, B j) + B n := by
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt (Finset.mem_range.mp hk)
      rw [Finset.sum_Ico_succ_top hkn]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih]
    rw [Finset.sum_Ico_succ_top (le_refl n)]
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Finset.sum_const,
      Finset.card_range, add_assoc]
    rw [add_nsmul, one_nsmul]

end ECDLP.R351
