import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

namespace B56G_1

open Finset

private theorem sum_smul_comm {ι κ G : Type*} [AddCommGroup G]
    (s : Finset ι) (t : Finset κ) (f : ι → κ → G) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [sum_insert ha, ih, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => (sum_insert (f := fun i => f i j) ha).symm

private theorem sum_smul_left {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (s : Finset ι) (f : ι → F) (P : G) :
    (∑ i ∈ s, f i) • P = ∑ i ∈ s, f i • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_smul, ih]

private theorem smul_sum_right {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (s : Finset ι) (c : F) (f : ι → G) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, smul_add, ih]

private theorem linear_map_lincomb {ι κ F : Type*} [Field F]
    (L : (ι → F) →ₗ[F] F) (s : Finset κ) (ρ : κ → F) (w : κ → ι → F) :
    L (fun i => ∑ k ∈ s, ρ k * w k i) = ∑ k ∈ s, ρ k * L (w k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hz : (fun _ : ι => (0 : F)) = 0 := rfl
      simp only [sum_empty, hz, map_zero]
  | insert a s ha ih =>
      have hfun : (fun i => ∑ k ∈ insert a s, ρ k * w k i) =
          ρ a • w a + (fun i => ∑ k ∈ s, ρ k * w k i) := by
        funext i; simp only [sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfun, map_add, map_smul, smul_eq_mul, ih, sum_insert ha]

/-- `HyperNova` (Kothapalli-Setty CRYPTO 2023) Linearized-CCS (`LCCS`) Multi-Instance Folding Scheme
    over ANY `Field F` and `Module F G`: Evaluation Folding, Commitment Folding & 2-Challenge Extraction. -/
theorem hypernova_linearized_ccs_folding
    {ι κ τ F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (I : Finset ι) (K : Finset κ) (G0 : ι → G)
    (L : τ → (ι → F) →ₗ[F] F) (w : κ → ι → F) (v : κ → τ → F) (ρ : κ → F) :
    let wFold : ι → F := fun i => ∑ k ∈ K, ρ k * w k i
    ((∀ k ∈ K, ∀ j : τ, L j (w k) = v k j) →
      ∀ j : τ, L j wFold = ∑ k ∈ K, ρ k * v k j) ∧
    (∑ i ∈ I, wFold i • G0 i = ∑ k ∈ K, ρ k • (∑ i ∈ I, w k i • G0 i)) ∧
    (∀ (w1 w2 : ι → F) (v1 v2 : τ → F) (r1 r2 : F), r1 ≠ r2 →
      (∀ j : τ, L j (w1 + r1 • w2) = v1 j + r1 * v2 j) →
      (∀ j : τ, L j (w1 + r2 • w2) = v1 j + r2 * v2 j) →
      ∀ j : τ, L j w1 = v1 j ∧ L j w2 = v2 j) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hsat j
    rw [linear_map_lincomb]
    refine sum_congr rfl fun k hk => by rw [hsat k hk j]
  · calc ∑ i ∈ I, (∑ k ∈ K, ρ k * w k i) • G0 i
        = ∑ i ∈ I, ∑ k ∈ K, (ρ k * w k i) • G0 i := by
            refine sum_congr rfl fun i _ => sum_smul_left K (fun k => ρ k * w k i) (G0 i)
      _ = ∑ k ∈ K, ∑ i ∈ I, (ρ k * w k i) • G0 i := sum_smul_comm I K _
      _ = ∑ k ∈ K, ρ k • (∑ i ∈ I, w k i • G0 i) := by
            refine sum_congr rfl fun k _ => ?_
            rw [smul_sum_right]
            refine sum_congr rfl fun i _ => by rw [mul_smul]
  · intro w1 w2 v1 v2 r1 r2 hne h1 h2 j
    have e1 : (L j w1 - v1 j) + r1 * (L j w2 - v2 j) = 0 := by
      have hj := h1 j; rw [map_add, map_smul, smul_eq_mul] at hj
      calc (L j w1 - v1 j) + r1 * (L j w2 - v2 j) = (L j w1 + r1 * L j w2) - (v1 j + r1 * v2 j) := by ring
        _ = 0 := sub_eq_zero.mpr hj
    have e2 : (L j w1 - v1 j) + r2 * (L j w2 - v2 j) = 0 := by
      have hj := h2 j; rw [map_add, map_smul, smul_eq_mul] at hj
      calc (L j w1 - v1 j) + r2 * (L j w2 - v2 j) = (L j w1 + r2 * L j w2) - (v1 j + r2 * v2 j) := by ring
        _ = 0 := sub_eq_zero.mpr hj
    have hdiff : (r1 - r2) * (L j w2 - v2 j) = 0 := by
      calc (r1 - r2) * (L j w2 - v2 j)
          = ((L j w1 - v1 j) + r1 * (L j w2 - v2 j)) - ((L j w1 - v1 j) + r2 * (L j w2 - v2 j)) := by ring
        _ = 0 := by rw [e1, e2, sub_self]
    have h2' : L j w2 - v2 j = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have h1' : L j w1 - v1 j = 0 := by
      calc L j w1 - v1 j = ((L j w1 - v1 j) + r1 * (L j w2 - v2 j)) - r1 * (L j w2 - v2 j) := by ring
        _ = 0 := by rw [e1, h2']; ring
    exact ⟨sub_eq_zero.mp h1', sub_eq_zero.mp h2'⟩

end B56G_1
