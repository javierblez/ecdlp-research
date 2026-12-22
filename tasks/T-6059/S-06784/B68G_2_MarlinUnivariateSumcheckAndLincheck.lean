import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B68G_2

private theorem geom_sum_mul {F : Type*} [CommRing F] (r : F) :
    ∀ n : ℕ, (r - 1) * ∑ k ∈ Finset.range n, r ^ k = r ^ n - 1 := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem sum_comm_local {α β F : Type*} [CommRing F]
    (s : Finset α) (t : Finset β) (f : α → β → F) :
    (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.sum_insert ha]

/-- `Marlin` (Chiesa-Hu-Maller-Mishra-Vesely-Ward, EUROCRYPT 2020) Univariate Sumcheck, Root-of-Unity
    Geometric Vanishing, Holographic Sparse `Lincheck` Transposition & Rational-Sum Clearing Theorem. -/
theorem marlin_univariate_sumcheck_and_lincheck
    {ι κ F : Type*} [DecidableEq ι] [Field F] :
    (∀ (ω : F) (n j : ℕ), ω ^ n = 1 → ω ^ j ≠ 1 →
      ∑ k ∈ Finset.range n, (ω ^ j) ^ k = 0) ∧
    (∀ (H : Finset ι) (a f g h vH : ι → F) (c : F),
      (∀ i ∈ H, vH i = 0) →
      (∀ i ∈ H, f i = a i * g i + c + vH i * h i) →
      (∑ i ∈ H, a i * g i = 0) →
      ∑ i ∈ H, f i = (H.card : F) * c) ∧
    (∀ (H : Finset ι) (K : Finset κ) (row col : κ → ι) (val : κ → F)
      (L : F → ι → F) (z : ι → F) (α : F),
      (∀ k ∈ K, row k ∈ H ∧ col k ∈ H) →
      (∑ i ∈ H, (∑ k ∈ K, if row k = i then val k * z (col k) else 0) * L α i =
        ∑ k ∈ K, val k * z (col k) * L α (row k)) ∧
      (∑ k ∈ K, val k * z (col k) * L α (row k) =
        ∑ j ∈ H, z j * (∑ k ∈ K, if col k = j then val k * L α (row k) else 0))) ∧
    (∀ (K : Finset κ) (row col : κ → ι) (pt : ι → F) (val : κ → F) (α β vA vB : F),
      (∀ k ∈ K, α - pt (row k) ≠ 0 ∧ β - pt (col k) ≠ 0) →
      vA * vB * ∑ k ∈ K, val k * ((α - pt (row k)) * (β - pt (col k)))⁻¹ =
        ∑ k ∈ K, val k * (vA / (α - pt (row k))) * (vB / (β - pt (col k)))) := by
  have hgeom : ∀ (ω : F) (n j : ℕ), ω ^ n = 1 → ω ^ j ≠ 1 →
      ∑ k ∈ Finset.range n, (ω ^ j) ^ k = 0 := by
    intro ω n j hwn hwj
    have hmul := geom_sum_mul (ω ^ j) n
    have hpow : (ω ^ j) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hwn, one_pow]
    rw [hpow, sub_self] at hmul
    have hne : ω ^ j - 1 ≠ 0 := sub_ne_zero.mpr hwj
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hsumcheck : ∀ (H : Finset ι) (a f g h vH : ι → F) (c : F),
      (∀ i ∈ H, vH i = 0) →
      (∀ i ∈ H, f i = a i * g i + c + vH i * h i) →
      (∑ i ∈ H, a i * g i = 0) →
      ∑ i ∈ H, f i = (H.card : F) * c := by
    intro H a f g h vH c hvH hdecomp hzero
    have hsimp : ∑ i ∈ H, f i = ∑ i ∈ H, (a i * g i + c) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hdecomp i hi, hvH i hi, zero_mul, add_zero]
    rw [hsimp, Finset.sum_add_distrib, hzero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hlincheck : ∀ (H : Finset ι) (K : Finset κ) (row col : κ → ι) (val : κ → F)
      (L : F → ι → F) (z : ι → F) (α : F),
      (∀ k ∈ K, row k ∈ H ∧ col k ∈ H) →
      (∑ i ∈ H, (∑ k ∈ K, if row k = i then val k * z (col k) else 0) * L α i =
        ∑ k ∈ K, val k * z (col k) * L α (row k)) ∧
      (∑ k ∈ K, val k * z (col k) * L α (row k) =
        ∑ j ∈ H, z j * (∑ k ∈ K, if col k = j then val k * L α (row k) else 0)) := by
    intro H K row col val L z α hmem
    constructor
    · have hstep1 : (∑ i ∈ H, (∑ k ∈ K, if row k = i then val k * z (col k) else 0) * L α i) =
          ∑ i ∈ H, ∑ k ∈ K, (if row k = i then val k * z (col k) * L α i else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro k _
        split_ifs <;> ring
      rw [hstep1, sum_comm_local]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Finset.sum_ite_eq H (row k) (fun i => val k * z (col k) * L α i)]
      simp [(hmem k hk).1]
    · symm
      have hstep1 : (∑ j ∈ H, z j * (∑ k ∈ K, if col k = j then val k * L α (row k) else 0)) =
          ∑ j ∈ H, ∑ k ∈ K, (if col k = j then val k * z j * L α (row k) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        split_ifs <;> ring
      rw [hstep1, sum_comm_local]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Finset.sum_ite_eq H (col k) (fun j => val k * z j * L α (row k))]
      simp [(hmem k hk).2]
  have hrat : ∀ (K : Finset κ) (row col : κ → ι) (pt : ι → F) (val : κ → F) (α β vA vB : F),
      (∀ k ∈ K, α - pt (row k) ≠ 0 ∧ β - pt (col k) ≠ 0) →
      vA * vB * ∑ k ∈ K, val k * ((α - pt (row k)) * (β - pt (col k)))⁻¹ =
        ∑ k ∈ K, val k * (vA / (α - pt (row k))) * (vB / (β - pt (col k))) := by
    intro K row col pt val α β vA vB _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  exact ⟨hgeom, hsumcheck, hlincheck, hrat⟩

end B68G_2
