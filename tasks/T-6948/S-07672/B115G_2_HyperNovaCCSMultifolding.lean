import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B115G_2

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `HyperNova` (Kothapalli-Setty, CRYPTO 2024) `ν`-Instance Linearized `CCS` (`LCCCS`) Multifolding:
    Pedersen Witness Folding, Matrix-Vector Linearity & `γ`-Batched Sum-Check Target Theorem. -/
theorem hypernova_ccs_multifolding
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (nu m : ℕ) (W : ℕ → ℕ → F) (r Mrow : ℕ → F) (ρ : F) (G : ℕ → Gp) (H : Gp),
      let C := fun k => (∑ l ∈ Finset.range m, smul (W k l) (G l)) + smul (r k) H
      let W' := fun l => ∑ k ∈ Finset.range nu, ρ ^ k * W k l
      let r' := ∑ k ∈ Finset.range nu, ρ ^ k * r k
      (∑ k ∈ Finset.range nu, smul (ρ ^ k) (C k)) =
        (∑ l ∈ Finset.range m, smul (W' l) (G l)) + smul r' H ∧
      (∑ l ∈ Finset.range m, Mrow l * W' l) =
        ∑ k ∈ Finset.range nu, ρ ^ k * (∑ l ∈ Finset.range m, Mrow l * W k l)) ∧
    (∀ (nu t n m : ℕ) (L : ℕ → F) (M : ℕ → ℕ → ℕ → F) (W : ℕ → ℕ → F) (γ : F),
      let v := fun k j => ∑ row ∈ Finset.range n, L row * (∑ l ∈ Finset.range m, M j row l * W k l)
      (∑ k ∈ Finset.range nu, ∑ j ∈ Finset.range t, γ ^ (k * t + j) * v k j) =
        ∑ row ∈ Finset.range n, L row *
          (∑ k ∈ Finset.range nu, ∑ j ∈ Finset.range t,
            γ ^ (k * t + j) * (∑ l ∈ Finset.range m, M j row l * W k l))) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ a : F, smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (K : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range K, smul (f i) P) = smul (∑ i ∈ Finset.range K, f i) P := by
    intro K f P
    induction K with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (a : F) (K : ℕ) (g : ℕ → Gp),
      smul a (∑ i ∈ Finset.range K, g i) = ∑ i ∈ Finset.range K, smul a (g i) := by
    intro a K g
    induction K with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  constructor
  · intro nu m W r Mrow ρ G H C W' r'
    constructor
    · have hexp : (∑ k ∈ Finset.range nu, smul (ρ ^ k) (C k)) =
          (∑ k ∈ Finset.range nu, ∑ l ∈ Finset.range m, smul (ρ ^ k * W k l) (G l)) +
          (∑ k ∈ Finset.range nu, smul (ρ ^ k * r k) H) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [C]
        rw [haddR, hsumR, ← hmul]
        congr 1
        exact Finset.sum_congr rfl fun l _ => (hmul (ρ ^ k) (W k l) (G l)).symm
      rw [hexp, sum_range_comm, hsumL]
      congr 1
      exact Finset.sum_congr rfl fun l _ => hsumL nu (fun k => ρ ^ k * W k l) (G l)
    · have h1 : (∑ l ∈ Finset.range m, Mrow l * W' l) =
          ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range nu, ρ ^ k * (Mrow l * W k l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [W']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, sum_range_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  · intro nu t n m L M W γ v
    have hstep1 : (∑ k ∈ Finset.range nu, ∑ j ∈ Finset.range t, γ ^ (k * t + j) * v k j) =
        ∑ k ∈ Finset.range nu, ∑ row ∈ Finset.range n,
          ∑ j ∈ Finset.range t, L row * (γ ^ (k * t + j) * ∑ l ∈ Finset.range m, M j row l * W k l) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinner : (∑ j ∈ Finset.range t, γ ^ (k * t + j) * v k j) =
          ∑ j ∈ Finset.range t, ∑ row ∈ Finset.range n,
            L row * (γ ^ (k * t + j) * ∑ l ∈ Finset.range m, M j row l * W k l) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [v]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun row _ => by ring
      rw [hinner, sum_range_comm]
    rw [hstep1, sum_range_comm]
    refine Finset.sum_congr rfl fun row _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

end B115G_2
