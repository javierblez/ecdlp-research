import Mathlib.Tactic

/-!
# T-8109: Pippenger triangular running-sum bucket collapse by induction

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R351` proving:
1. `ECDLP.R351.H2`: for any bucket sequence `B : ℕ → ℤ` and any `K : ℕ`,
   `runningSum B K + weightedSum B K = (K + 1) * bucketSum B K` by induction on `K`.
2. `ECDLP.R351.runningSum_closed_form`: `runningSum B K = ∑ i ∈ Finset.range K, (K - i : ℤ) * B i`.
3. `ECDLP.R351.pippenger_reverse_collapse`: applying `runningSum` to the reversed bucket
   sequence `i ↦ B (K - i)` computes the exact weighted bucket sum
   `∑ i ∈ Finset.range K, (i + 1 : ℤ) * B (i + 1)`.
4. `ECDLP.R351.pippenger_group_collapse`: generalization of `H2` to any `AddCommGroup E`
   (covering elliptic-curve point buckets directly).
-/

namespace ECDLP.R351

/-- Partial sum of the first `K` bucket totals: `∑_{i=0}^{K-1} B i`. -/
def bucketSum (B : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => bucketSum B k + B k

/-- Linearly weighted bucket sum: `∑_{i=0}^{K-1} (i + 1) * B i`. -/
def weightedSum (B : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => weightedSum B k + ((k + 1 : ℕ) : ℤ) * B k

/-- Pippenger triangular running-sum accumulator:
`runningSum B (k + 1) = runningSum B k + bucketSum B (k + 1)`. -/
def runningSum (B : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => runningSum B k + bucketSum B (k + 1)

/-- **T-8109 target theorem `ECDLP.R351.H2`**:
For any sequence of bucket totals `B : ℕ → ℤ` and any `K : ℕ`,
`runningSum B K + weightedSum B K = (K + 1) * bucketSum B K`. -/
theorem H2 (B : ℕ → ℤ) (K : ℕ) :
    runningSum B K + weightedSum B K = ((K + 1 : ℕ) : ℤ) * bucketSum B K := by
  induction K with
  | zero =>
    simp [runningSum, weightedSum, bucketSum]
  | succ k ih =>
    simp only [runningSum, weightedSum, bucketSum]
    push_cast at ih ⊢
    linarith

/-- Closed-form Finset expansion of `bucketSum`. -/
theorem bucketSum_eq_sum (B : ℕ → ℤ) (K : ℕ) :
    bucketSum B K = ∑ i ∈ Finset.range K, B i := by
  induction K with
  | zero => simp [bucketSum]
  | succ k ih =>
    rw [bucketSum, Finset.sum_range_succ, ih]

/-- Closed-form Finset expansion of `weightedSum`. -/
theorem weightedSum_eq_sum (B : ℕ → ℤ) (K : ℕ) :
    weightedSum B K = ∑ i ∈ Finset.range K, ((i + 1 : ℕ) : ℤ) * B i := by
  induction K with
  | zero => simp [weightedSum]
  | succ k ih =>
    rw [weightedSum, Finset.sum_range_succ, ih]

/-- Index reversal establishes that Pippenger's two-pass running-sum accumulator
on buckets traversed in reverse order (`B_K, B_{K-1}, ..., B_1`, i.e. `i ↦ B (K - i)`)
computes the exact target weighted sum `∑_{m=1}^{K} m * B m`. -/
theorem pippenger_reverse_collapse (B : ℕ → ℤ) (K : ℕ) :
    runningSum (fun i => B (K - i)) K =
      ∑ i ∈ Finset.range K, ((i + 1 : ℕ) : ℤ) * B (i + 1) := by
  have hH2 := H2 (fun i => B (K - i)) K
  rw [bucketSum_eq_sum, weightedSum_eq_sum] at hH2
  have hdiff :
      runningSum (fun i => B (K - i)) K =
        ∑ i ∈ Finset.range K, (((K + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) * B (K - i) := by
    have hmul :
        ((K + 1 : ℕ) : ℤ) * (∑ i ∈ Finset.range K, B (K - i)) -
          (∑ i ∈ Finset.range K, ((i + 1 : ℕ) : ℤ) * B (K - i)) =
        ∑ i ∈ Finset.range K, (((K + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) * B (K - i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    linarith
  rw [hdiff]
  -- Reindex i ↦ K - 1 - i using Finset.sum_range_reflect
  have href := Finset.sum_range_reflect (fun i => ((i + 1 : ℕ) : ℤ) * B (i + 1)) K
  rw [← href]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hilt : i < K := Finset.mem_range.mp hi
  have hidx1 : K - 1 - i + 1 = K - i := by omega
  have hcoeff : ((K + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = ((K - 1 - i + 1 : ℕ) : ℤ) := by
    omega
  rw [hcoeff, hidx1]

/-- Additive commutative group version of `bucketSum` for elliptic-curve point buckets. -/
def groupBucketSum {E : Type*} [AddCommGroup E] (B : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => groupBucketSum B k + B k

/-- Additive commutative group version of `weightedSum` for elliptic-curve point buckets. -/
def groupWeightedSum {E : Type*} [AddCommGroup E] (B : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => groupWeightedSum B k + (k + 1) • B k

/-- Additive commutative group version of `runningSum` for elliptic-curve point buckets. -/
def groupRunningSum {E : Type*} [AddCommGroup E] (B : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => groupRunningSum B k + groupBucketSum B (k + 1)

/-- `AddCommGroup` generalization of `ECDLP.R351.H2` for elliptic-curve points:
`groupRunningSum B K + groupWeightedSum B K = (K + 1) • groupBucketSum B K`. -/
theorem pippenger_group_collapse {E : Type*} [AddCommGroup E] (B : ℕ → E) (K : ℕ) :
    groupRunningSum B K + groupWeightedSum B K = (K + 1) • groupBucketSum B K := by
  induction K with
  | zero =>
    simp [groupRunningSum, groupWeightedSum, groupBucketSum]
  | succ k ih =>
    simp only [groupRunningSum, groupWeightedSum, groupBucketSum]
    calc
      (groupRunningSum B k + (groupBucketSum B k + B k)) +
          (groupWeightedSum B k + (k + 1) • B k)
          = (groupRunningSum B k + groupWeightedSum B k) + groupBucketSum B k +
              (B k + (k + 1) • B k) := by abel
      _ = (k + 1) • groupBucketSum B k + groupBucketSum B k +
            (B k + (k + 1) • B k) := by rw [ih]
      _ = (k + 1 + 1) • (groupBucketSum B k + B k) := by
            simp only [smul_add, add_nsmul, one_nsmul]
            abel

end ECDLP.R351
