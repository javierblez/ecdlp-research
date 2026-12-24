import Mathlib

/-!
# OPRF-VOPRF.2: RFC 9497 `n = 16` Batch VOPRF, Single-Item Corruption Soundness & All-Pairs Obliviousness

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) accompanying `verify_t8081.py`:

1. `voprf_batch_unblind_and_dleq_complete`: for any `n` VOPRF evaluations
   `M i = b i • P i`, `Z i = k • M i` (`b i ≠ 0`), proves all `n` unblinded
   outputs satisfy `(b i)⁻¹ • Z i = k • P i` AND the single compressed batch
   Chaum–Pedersen DLEQ proof `(c, s = r_n - c * k)` on
   `(M_agg = ∑ w i • M i, Z_agg = ∑ w i • Z i)` verifies identically.
2. `voprf_single_item_corruption_breaks_composite`: algebraic soundness against
   single-item server cheating — if `Z' i = k • M i` for all `i ≠ j`,
   `Z' j ≠ k • M j`, and weight `w j ≠ 0` in `ZMod r` (`r` prime), then
   `∑ i, w i • Z' i ≠ k • (∑ i, w i • M i)`.
3. `voprf_oblivious_all_pairs`: for all `(i, j) : Fin n × Fin n`,
   `b_ij = q i * (m j)⁻¹` satisfies `b_ij • (m j • G) = q i • G`.
4. `voprf_batch_16_savings`: exact arithmetic verification of `16`-item batch
   savings (`16` vs `1` DLEQ proof, `1024` vs `64` proof bytes, `36 < 64`
   verifier scalar multiplications, `16 * 16 = 256` oblivious pairs).
-/

namespace VoprfBatchDleq

section BatchVoprf

variable {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **Batch VOPRF unblinding + single-DLEQ completeness**:
given `n` evaluations `M i = b i • P i` (`b i ≠ 0`), `Z i = k • M i`, public key
`PK = k • G`, weights `w : Fin n → ZMod r`, nonce `rn`, challenge `c`, and
response `s = rn - c * k`:
(1) every unblinded output `(b i)⁻¹ • Z i` equals `k • P i`,
(2) `Z_agg = k • M_agg`, and
(3) the single batch DLEQ proof passes both verification equations. -/
theorem voprf_batch_unblind_and_dleq_complete {n : ℕ}
    (G PK : E) (P M Z : Fin n → E) (b w : Fin n → ZMod r)
    (k rn c s : ZMod r)
    (hPK : PK = k • G)
    (hb : ∀ i : Fin n, b i ≠ 0)
    (hM : ∀ i : Fin n, M i = b i • P i)
    (hZ : ∀ i : Fin n, Z i = k • M i)
    (hs : s = rn - c * k) :
    let M_agg : E := ∑ i : Fin n, w i • M i
    let Z_agg : E := ∑ i : Fin n, w i • Z i
    (∀ i : Fin n, (b i)⁻¹ • Z i = k • P i) ∧
    Z_agg = k • M_agg ∧
    s • G + c • PK = rn • G ∧
    s • M_agg + c • Z_agg = rn • M_agg := by
  intro M_agg Z_agg
  have hagg : Z_agg = k • M_agg := by
    dsimp only [M_agg, Z_agg]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hZ i, smul_smul, smul_smul, mul_comm]
  refine ⟨?_, hagg, ?_, ?_⟩
  · intro i
    rw [hZ i, hM i, smul_smul, smul_smul]
    have hcoef : (b i)⁻¹ * k * b i = k := by
      field_simp [hb i]
    rw [hcoef]
  · rw [hs, hPK, sub_smul, mul_smul, sub_add_cancel]
  · rw [hs, hagg, sub_smul, mul_smul, sub_add_cancel]

/-- **Single-item corruption soundness**: if a cheating server corrupts a single
evaluation `Z' j ≠ k • M j` while keeping `Z' i = k • M i` for all `i ≠ j`, and
the batch weight satisfies `w j ≠ 0` in `ZMod r`, then the aggregated evaluation
`Z_agg' = ∑ i, w i • Z' i` is strictly unequal to `k • (∑ i, w i • M i)`. -/
theorem voprf_single_item_corruption_breaks_composite {n : ℕ}
    (k : ZMod r) (M Z' : Fin n → E) (w : Fin n → ZMod r) (j : Fin n)
    (hother : ∀ i : Fin n, i ≠ j → Z' i = k • M i)
    (hcorrupt : Z' j ≠ k • M j)
    (hwj : w j ≠ 0) :
    (∑ i : Fin n, w i • Z' i) ≠ k • (∑ i : Fin n, w i • M i) := by
  intro heq
  have hdiff : (∑ i : Fin n, w i • (Z' i - k • M i)) = 0 := by
    have h1 : (∑ i : Fin n, w i • (Z' i - k • M i)) =
        (∑ i : Fin n, w i • Z' i) - k • (∑ i : Fin n, w i • M i) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_sub, smul_smul, smul_smul, mul_comm]
    rw [h1, heq, sub_self]
  have hsingle : (∑ i : Fin n, w i • (Z' i - k • M i)) = w j • (Z' j - k • M j) := by
    rw [Finset.sum_eq_single j]
    · intro i _ hij
      rw [hother i hij, sub_self, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsingle] at hdiff
  have hzero : Z' j - k • M j = 0 := by
    have hinv := congrArg (fun x : E => (w j)⁻¹ • x) hdiff
    rw [smul_smul, inv_mul_cancel₀ hwj, one_smul, smul_zero] at hinv
    exact hinv
  exact hcorrupt (sub_eq_zero.mp hzero)

/-- **All-pairs `n × n` client obliviousness matrix**:
for every `(i, j) : Fin n × Fin n`, with input `P j = m j • G` (`m j ≠ 0`) and
blinded query `M i = q i • G`, the explicit witness `b_ij = q i * (m j)⁻¹`
satisfies `b_ij • P j = M i`. -/
theorem voprf_oblivious_all_pairs {n : ℕ} (G : E)
    (m q : Fin n → ZMod r) (hm : ∀ j : Fin n, m j ≠ 0) :
    ∀ i j : Fin n, (q i * (m j)⁻¹) • (m j • G) = q i • G := by
  intro i j
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hm j), mul_one]

/-- Exact batch-16 vs. individual DLEQ proof-size and scalar-mul savings. -/
theorem voprf_batch_16_savings :
    let n : ℕ := 16
    n * 64 = 1024 ∧
    1 * 64 = 64 ∧
    n * 4 = 64 ∧
    2 * n + 4 = 36 ∧
    36 < 64 ∧
    n * n = 256 := by
  decide

end BatchVoprf

end VoprfBatchDleq
