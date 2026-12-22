import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B94G_1

/-- `Ligero` / `Brakedown` Matrix-Encoded Linear-Time Polynomial Commitment: Interleaved Codeword Proximity,
    Tensor-Product Evaluation Reduction & Quadratic Hadamard Batch Check (CCS 2017 / CRYPTO 2023). -/
theorem ligero_brakedown_matrix_linear_time_pcs
    {F : Type*} [CommRing F] :
    (∀ (M N : ℕ) (U G_enc : ℕ → ℕ → F) (r : ℕ → F) (k : ℕ),
      let C := fun i c => ∑ j ∈ Finset.range N, U i j * G_enc j c
      (∑ i ∈ Finset.range M, r i * C i k) =
      ∑ j ∈ Finset.range N, (∑ i ∈ Finset.range M, r i * U i j) * G_enc j k) ∧
    (∀ (M N : ℕ) (U G_enc : ℕ → ℕ → F) (q_L q_R : ℕ → F) (k : ℕ),
      let C := fun i c => ∑ j ∈ Finset.range N, U i j * G_enc j c
      let v_eval := fun j => ∑ i ∈ Finset.range M, q_L i * U i j
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, q_L i * U i j * q_R j) =
        (∑ j ∈ Finset.range N, v_eval j * q_R j) ∧
      (∑ i ∈ Finset.range M, q_L i * C i k) =
        ∑ j ∈ Finset.range N, v_eval j * G_enc j k) ∧
    (∀ (M N : ℕ) (U_A U_B U_C : ℕ → ℕ → F) (α q_R : ℕ → F),
      (∀ i, i < M → ∀ j, j < N → U_A i j * U_B i j = U_C i j) →
      (∑ i ∈ Finset.range M, α i * ∑ j ∈ Finset.range N, (U_A i j * U_B i j - U_C i j) * q_R j) = 0) := by
  have hsum_comm : ∀ (P Q : ℕ) (g : ℕ → ℕ → F),
      (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range Q, g i j) =
      ∑ j ∈ Finset.range Q, ∑ i ∈ Finset.range P, g i j := by
    intro P Q g
    induction P with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hprox : ∀ (M N : ℕ) (U G_enc : ℕ → ℕ → F) (r : ℕ → F) (k : ℕ),
      (∑ i ∈ Finset.range M, r i * ∑ j ∈ Finset.range N, U i j * G_enc j k) =
      ∑ j ∈ Finset.range N, (∑ i ∈ Finset.range M, r i * U i j) * G_enc j k := by
    intro M N U G_enc r k
    have h1 : (∑ i ∈ Finset.range M, r i * ∑ j ∈ Finset.range N, U i j * G_enc j k) =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, r i * U i j * G_enc j k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hsum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  refine ⟨hprox, ?_, ?_⟩
  · intro M N U G_enc q_L q_R k C v_eval
    constructor
    · rw [hsum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    · exact hprox M N U G_enc q_L k
  · intro M N U_A U_B U_C α q_R hhad
    refine Finset.sum_eq_zero fun i hi => ?_
    have hrow : (∑ j ∈ Finset.range N, (U_A i j * U_B i j - U_C i j) * q_R j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hhad i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj), sub_self, zero_mul]
    rw [hrow, mul_zero]

end B94G_1
