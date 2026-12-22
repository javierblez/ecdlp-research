import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B84G_1

def mult {F : Type*} [CommRing F] (N : ℕ) (idx : ℕ → ℕ) (j : ℕ) : F :=
  ∑ i ∈ Finset.range N, if idx i = j then 1 else 0

def fracAdd {F : Type*} [CommRing F] (a b : F × F) : F × F :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def fracTree {F : Type*} [CommRing F] : ℕ → (ℕ → F × F) → ℕ → F × F
  | 0, leaf, k => leaf k
  | d + 1, leaf, k =>
      let prev := fracTree d leaf
      fracAdd (prev (2 * k)) (prev (2 * k + 1))

/-- `LogUp` (Haböck, 2022) & `LogUp-GKR` (Papini-Haböck, 2023) Multiset Lookup & Fractional-Tree Theorem:
    Multiplicity Conservation, Rational Lookup Identity, Helper-Column Soundness & `d`-Layer Tree Collapse. -/
theorem logup_and_logup_gkr_fractional_tree {F : Type*} [CommRing F] :
    (∀ (N M : ℕ) (idx : ℕ → ℕ) (inv_t : ℕ → F), (∀ i, i < N → idx i < M) →
      (∑ j ∈ Finset.range M, mult (F := F) N idx j) = (N : F) ∧
      (∑ i ∈ Finset.range N, inv_t (idx i)) = ∑ j ∈ Finset.range M, mult N idx j * inv_t j) ∧
    (∀ (N M : ℕ) (idx : ℕ → ℕ) (x : F) (t f inv_t h g : ℕ → F),
      (∀ i, i < N → idx i < M ∧ f i = t (idx i)) →
      (∀ j, j < M → (x - t j) * inv_t j = 1) →
      (∀ i, i < N → (x - f i) * h i = 1) →
      (∀ j, j < M → (x - t j) * g j = mult N idx j) →
      (∀ i, i < N → h i = inv_t (idx i)) ∧
      (∀ j, j < M → g j = mult N idx j * inv_t j) ∧
      (∑ i ∈ Finset.range N, h i) = ∑ j ∈ Finset.range M, g j) ∧
    (∀ (d : ℕ) (leaf : ℕ → F × F) (v : ℕ → F),
      (∀ k, k < 2 ^ d → (leaf k).2 * v k = (leaf k).1) →
      (fracTree d leaf 0).2 * (∑ k ∈ Finset.range (2 ^ d), v k) = (fracTree d leaf 0).1) := by
  have hsum_comm : ∀ (A B : ℕ) (g : ℕ → ℕ → F),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, g i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, g i j := by
    intro A B g
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hlogup : ∀ (N M : ℕ) (idx : ℕ → ℕ) (inv_t : ℕ → F), (∀ i, i < N → idx i < M) →
      (∑ j ∈ Finset.range M, mult (F := F) N idx j) = (N : F) ∧
      (∑ i ∈ Finset.range N, inv_t (idx i)) = ∑ j ∈ Finset.range M, mult N idx j * inv_t j := by
    intro N M idx inv_t hlt
    constructor
    · unfold mult
      rw [hsum_comm]
      have h1 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, if idx i = j then (1 : F) else 0) =
          ∑ _i ∈ Finset.range N, (1 : F) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [Finset.sum_ite_eq, Finset.mem_range.mpr (hlt i (Finset.mem_range.mp hi))]
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · unfold mult
      have hrhs : (∑ j ∈ Finset.range M, (∑ i ∈ Finset.range N, if idx i = j then (1 : F) else 0) * inv_t j) =
          ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range N, if idx i = j then inv_t j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : idx i = j <;> simp [h]
      rw [hrhs, hsum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.sum_ite_eq, Finset.mem_range.mpr (hlt i (Finset.mem_range.mp hi))]
  have hhelper : ∀ (N M : ℕ) (idx : ℕ → ℕ) (x : F) (t f inv_t h g : ℕ → F),
      (∀ i, i < N → idx i < M ∧ f i = t (idx i)) →
      (∀ j, j < M → (x - t j) * inv_t j = 1) →
      (∀ i, i < N → (x - f i) * h i = 1) →
      (∀ j, j < M → (x - t j) * g j = mult N idx j) →
      (∀ i, i < N → h i = inv_t (idx i)) ∧
      (∀ j, j < M → g j = mult N idx j * inv_t j) ∧
      (∑ i ∈ Finset.range N, h i) = ∑ j ∈ Finset.range M, g j := by
    intro N M idx x t f inv_t h g hidx hinv hh hg
    have hh_eq : ∀ i, i < N → h i = inv_t (idx i) := by
      intro i hi
      obtain ⟨hlt, hfi⟩ := hidx i hi
      have h1 := hinv (idx i) hlt
      have h2 := hh i hi
      rw [hfi] at h2
      calc h i = ((x - t (idx i)) * inv_t (idx i)) * h i := by rw [h1, one_mul]
        _ = inv_t (idx i) * ((x - t (idx i)) * h i) := by ring
        _ = inv_t (idx i) := by rw [h2, mul_one]
    have hg_eq : ∀ j, j < M → g j = mult N idx j * inv_t j := by
      intro j hj
      have h1 := hinv j hj
      have h2 := hg j hj
      calc g j = ((x - t j) * inv_t j) * g j := by rw [h1, one_mul]
        _ = ((x - t j) * g j) * inv_t j := by ring
        _ = mult N idx j * inv_t j := by rw [h2]
    refine ⟨hh_eq, hg_eq, ?_⟩
    have hsum_h : (∑ i ∈ Finset.range N, h i) = ∑ i ∈ Finset.range N, inv_t (idx i) :=
      Finset.sum_congr rfl fun i hi => hh_eq i (Finset.mem_range.mp hi)
    have hsum_g : (∑ j ∈ Finset.range M, g j) = ∑ j ∈ Finset.range M, mult N idx j * inv_t j :=
      Finset.sum_congr rfl fun j hj => hg_eq j (Finset.mem_range.mp hj)
    rw [hsum_h, hsum_g]
    exact (hlogup N M idx inv_t fun i hi => (hidx i hi).1).2
  have htree : ∀ (d : ℕ) (leaf : ℕ → F × F) (v : ℕ → F),
      (∀ k, k < 2 ^ d → (leaf k).2 * v k = (leaf k).1) →
      (fracTree d leaf 0).2 * (∑ k ∈ Finset.range (2 ^ d), v k) = (fracTree d leaf 0).1 := by
    have hgen : ∀ (d : ℕ) (leaf : ℕ → F × F) (v : ℕ → F) (k : ℕ),
        (∀ i, i < 2 ^ d → (leaf (k * 2 ^ d + i)).2 * v (k * 2 ^ d + i) = (leaf (k * 2 ^ d + i)).1) →
        (fracTree d leaf k).2 * (∑ i ∈ Finset.range (2 ^ d), v (k * 2 ^ d + i)) = (fracTree d leaf k).1 := by
      intro d
      induction d with
      | zero =>
        intro leaf v k hleaf
        simpa [fracTree] using hleaf 0 (by omega)
      | succ d ih =>
        intro leaf v k hleaf
        change (fracAdd (fracTree d leaf (2 * k)) (fracTree d leaf (2 * k + 1))).2 *
            (∑ i ∈ Finset.range (2 ^ (d + 1)), v (k * 2 ^ (d + 1) + i)) =
          (fracAdd (fracTree d leaf (2 * k)) (fracTree d leaf (2 * k + 1))).1
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        have hsplit : (∑ i ∈ Finset.range (2 ^ (d + 1)), v (k * 2 ^ (d + 1) + i)) =
            (∑ i ∈ Finset.range (2 ^ d), v ((2 * k) * 2 ^ d + i)) +
            (∑ i ∈ Finset.range (2 ^ d), v ((2 * k + 1) * 2 ^ d + i)) := by
          rw [hpow, Finset.sum_range_add]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; ring
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; ring
        have hl : ∀ i, i < 2 ^ d →
            (leaf ((2 * k) * 2 ^ d + i)).2 * v ((2 * k) * 2 ^ d + i) = (leaf ((2 * k) * 2 ^ d + i)).1 := by
          intro i hi
          have hidx : (2 * k) * 2 ^ d + i = k * 2 ^ (d + 1) + i := by rw [pow_succ]; ring
          rw [hidx]; exact hleaf i (by rw [hpow]; omega)
        have hr : ∀ i, i < 2 ^ d →
            (leaf ((2 * k + 1) * 2 ^ d + i)).2 * v ((2 * k + 1) * 2 ^ d + i) = (leaf ((2 * k + 1) * 2 ^ d + i)).1 := by
          intro i hi
          have hidx : (2 * k + 1) * 2 ^ d + i = k * 2 ^ (d + 1) + (2 ^ d + i) := by rw [pow_succ]; ring
          rw [hidx]; exact hleaf (2 ^ d + i) (by rw [hpow]; omega)
        have ihl := ih leaf v (2 * k) hl
        have ihr := ih leaf v (2 * k + 1) hr
        rw [hsplit]
        unfold fracAdd; dsimp only
        calc (fracTree d leaf (2 * k)).2 * (fracTree d leaf (2 * k + 1)).2 *
              ((∑ i ∈ Finset.range (2 ^ d), v (2 * k * 2 ^ d + i)) +
               (∑ i ∈ Finset.range (2 ^ d), v ((2 * k + 1) * 2 ^ d + i)))
            = ((fracTree d leaf (2 * k)).2 * ∑ i ∈ Finset.range (2 ^ d), v (2 * k * 2 ^ d + i)) *
                (fracTree d leaf (2 * k + 1)).2 +
              ((fracTree d leaf (2 * k + 1)).2 * ∑ i ∈ Finset.range (2 ^ d), v ((2 * k + 1) * 2 ^ d + i)) *
                (fracTree d leaf (2 * k)).2 := by ring
          _ = (fracTree d leaf (2 * k)).1 * (fracTree d leaf (2 * k + 1)).2 +
              (fracTree d leaf (2 * k + 1)).1 * (fracTree d leaf (2 * k)).2 := by rw [ihl, ihr]
    intro d leaf v hleaf
    simpa using hgen d leaf v 0 (by simpa using hleaf)
  exact ⟨hlogup, hhelper, htree⟩

end B84G_1
