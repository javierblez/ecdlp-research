import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B113G_2

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Hyrax` (Wahby et al., IEEE S&P 2018) `O(√N)` Matrix-Pedersen Multilinear `PCS`:
    Row-Collapse Homomorphism, Tensor Evaluation & `Σ`-Protocol Inner-Product Opening Theorem. -/
theorem hyrax_matrix_pedersen_multilinear_pcs
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (R C : ℕ) (M : ℕ → ℕ → F) (r L Rv : ℕ → F) (G : ℕ → Gp) (H : Gp),
      let T := fun i => (∑ j ∈ Finset.range C, smul (M i j) (G j)) + smul (r i) H
      let w := fun j => ∑ i ∈ Finset.range R, L i * M i j
      let r' := ∑ i ∈ Finset.range R, L i * r i
      (∑ i ∈ Finset.range R, smul (L i) (T i)) =
        (∑ j ∈ Finset.range C, smul (w j) (G j)) + smul r' H ∧
      (∑ j ∈ Finset.range C, w j * Rv j) =
        ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range C, L i * M i j * Rv j) ∧
    (∀ (C : ℕ) (w Rv d : ℕ → F) (r' s rA rB c : F) (G : ℕ → Gp) (G0 H : Gp),
      let v := ∑ j ∈ Finset.range C, w j * Rv j
      let T_fold := (∑ j ∈ Finset.range C, smul (w j) (G j)) + smul r' H
      let Cv := smul v G0 + smul s H
      let A := (∑ j ∈ Finset.range C, smul (d j) (G j)) + smul rA H
      let B := smul (∑ j ∈ Finset.range C, d j * Rv j) G0 + smul rB H
      let z := fun j => c * w j + d j
      let zr := c * r' + rA
      let zs := c * s + rB
      (∑ j ∈ Finset.range C, smul (z j) (G j)) + smul zr H = smul c T_fold + A ∧
      smul (∑ j ∈ Finset.range C, z j * Rv j) G0 + smul zs H = smul c Cv + B) := by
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
  · intro R C M r L Rv G H T w r'
    constructor
    · have hexp : (∑ i ∈ Finset.range R, smul (L i) (T i)) =
          (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range C, smul (L i * M i j) (G j)) +
          (∑ i ∈ Finset.range R, smul (L i * r i) H) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [T]
        rw [haddR, hsumR, ← hmul]
        congr 1
        exact Finset.sum_congr rfl fun j _ => (hmul (L i) (M i j) (G j)).symm
      rw [hexp, sum_range_comm, hsumL]
      congr 1
      refine Finset.sum_congr rfl fun j _ => hsumL R (fun i => L i * M i j) (G j)
    · have h1 : (∑ j ∈ Finset.range C, w j * Rv j) =
          ∑ j ∈ Finset.range C, ∑ i ∈ Finset.range R, L i * M i j * Rv j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [w]; rw [Finset.sum_mul]
      rw [h1, sum_range_comm]
  · intro C w Rv d r' s rA rB c G G0 H v T_fold Cv A B z zr zs
    constructor
    · dsimp only [z, zr, T_fold, A]
      have hsum : (∑ j ∈ Finset.range C, smul (c * w j + d j) (G j)) =
          smul c (∑ j ∈ Finset.range C, smul (w j) (G j)) +
          (∑ j ∈ Finset.range C, smul (d j) (G j)) := by
        rw [hsumR, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [haddL, hmul]
      rw [hsum, haddR, haddL, hmul]; abel
    · dsimp only [z, zs, Cv, B, v]
      have hdot : (∑ j ∈ Finset.range C, (c * w j + d j) * Rv j) =
          c * (∑ j ∈ Finset.range C, w j * Rv j) + ∑ j ∈ Finset.range C, d j * Rv j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdot, haddL, haddL, haddR, hmul, hmul]; abel

end B113G_2
