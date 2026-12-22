import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B100G_1

def evalPoly {F : Type*} [CommRing F] (n : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range n, c i * x ^ i

def foldVec {F : Type*} [CommRing F] (r : F) (c : ℕ → F) : ℕ → F :=
  fun j => c (2 * j) + r * c (2 * j + 1)

def foldN {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → ℕ → F
  | 0, _, c => c
  | d + 1, rs, c => foldN d (fun k => rs (k + 1)) (foldVec (rs 0) c)

def tensorWt {F : Type*} [CommRing F] : ℕ → (ℕ → F) → ℕ → F
  | 0, _, _ => 1
  | d + 1, rs, i => (if i % 2 = 0 then 1 else rs 0) * tensorWt d (fun k => rs (k + 1)) (i / 2)

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range (2 * m), f i) = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- `Gemini` (EUROCRYPT 2022) Elastic Multilinear-to-Univariate Tensor Folding:
    Odd-Even Split-and-Fold Check, `d`-Round Tensor Collapse & SRS Commitment Homomorphism Theorem. -/
theorem gemini_elastic_tensor_multilinear_folding
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (m : ℕ) (c : ℕ → F) (r β : F),
      let fe := evalPoly m (fun j => c (2 * j)) (β ^ 2)
      let fo := evalPoly m (fun j => c (2 * j + 1)) (β ^ 2)
      evalPoly (2 * m) c β = fe + β * fo ∧
      evalPoly (2 * m) c (-β) = fe - β * fo ∧
      2 * β * evalPoly m (foldVec r c) (β ^ 2) =
        β * (evalPoly (2 * m) c β + evalPoly (2 * m) c (-β)) +
        r * (evalPoly (2 * m) c β - evalPoly (2 * m) c (-β))) ∧
    (∀ (d : ℕ) (rs c : ℕ → F),
      foldN d rs c 0 = ∑ i ∈ Finset.range (2 ^ d), c i * tensorWt d rs i) ∧
    (∀ (m : ℕ) (c : ℕ → F) (r τ : F) (G : Gp),
      let C_f := ∑ i ∈ Finset.range (2 * m), smul (c i * τ ^ i) G
      let C_even := ∑ j ∈ Finset.range m, smul (c (2 * j) * (τ ^ 2) ^ j) G
      let C_odd := ∑ j ∈ Finset.range m, smul (c (2 * j + 1) * (τ ^ 2) ^ j) G
      let C_fold := ∑ j ∈ Finset.range m, smul (foldVec r c j * (τ ^ 2) ^ j) G
      C_f = C_even + smul τ C_odd ∧
      C_fold = C_even + smul r C_odd) := by
  have hzeroR : ∀ a : F, smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hsumR : ∀ (a : F) (M : ℕ) (g : ℕ → Gp),
      smul a (∑ j ∈ Finset.range M, g j) = ∑ j ∈ Finset.range M, smul a (g j) := by
    intro a M g
    induction M with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  refine ⟨?_, ?_, ?_⟩
  · intro m c r β fe fo
    have hpos : evalPoly (2 * m) c β = fe + β * fo := by
      dsimp only [evalPoly, fe, fo]
      rw [sum_range_two_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [pow_mul]
      · refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, pow_mul]; ring
    have hneg : evalPoly (2 * m) c (-β) = fe - β * fo := by
      dsimp only [evalPoly, fe, fo]
      rw [sum_range_two_mul, Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [pow_mul]; ring
      · refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, pow_mul]; ring
    have hfold : evalPoly m (foldVec r c) (β ^ 2) = fe + r * fo := by
      dsimp only [evalPoly, foldVec, fe, fo]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine ⟨hpos, hneg, ?_⟩
    rw [hpos, hneg, hfold]; ring
  · intro d
    induction d with
    | zero =>
      intro rs c
      simp [foldN, tensorWt]
    | succ k ih =>
      intro rs c
      dsimp only [foldN]
      rw [ih]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow, sum_range_two_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [foldVec, tensorWt]
      have hmod0 : (2 * j) % 2 = 0 := by omega
      have hdiv0 : (2 * j) / 2 = j := by omega
      have hmod1 : (2 * j + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * j + 1) / 2 = j := by omega
      rw [if_pos hmod0, hdiv0, if_neg hmod1, hdiv1]
      ring
  · intro m c r τ G C_f C_even C_odd C_fold
    constructor
    · dsimp only [C_f, C_even, C_odd]
      rw [sum_range_two_mul, Finset.sum_add_distrib, hsumR]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [pow_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hmul, pow_succ, pow_mul]; congr 1; ring
    · dsimp only [C_fold, C_even, C_odd, foldVec]
      rw [hsumR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hmul, ← haddL]; congr 1; ring

end B100G_1
