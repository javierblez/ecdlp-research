import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B99G_2

/-- `Groth-Kohlweiss` (EUROCRYPT 2015) `1-of-N` One-Out-of-Many Pedersen Proof:
    Binary Bit-Commitment Σ-Protocol & `N`-Element Logarithmic Ring-Proof Collapse Theorem. -/
theorem groth_kohlweiss_one_out_of_many_ring_proof
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (b r a s t x : F) (G H : Gp),
      let Cl := smul b G + smul r H
      let Ca := smul a G + smul s H
      let Cb := smul (a * b) G + smul t H
      let f := b * x + a
      let za := r * x + s
      let zb := r * (x - f) + t
      smul x Cl + Ca = smul f G + smul za H ∧
      smul (x - f) Cl + Cb = smul (x * b * (1 - b)) G + smul zb H ∧
      (b * (1 - b) = 0 →
        smul (x - f) Cl + Cb = smul zb H ∧
        f * (x - f) = (a * (1 - 2 * b)) * x - a ^ 2)) ∧
    (∀ (N d l : ℕ) (C : ℕ → Gp) (r x : F) (H : Gp) (p : ℕ → ℕ → F) (ρ : ℕ → F),
      l < N → C l = smul r H →
      let P_poly := fun i => (if i = l then x ^ d else 0) + ∑ k ∈ Finset.range d, p i k * x ^ k
      let D := fun k => (∑ i ∈ Finset.range N, smul (p i k) (C i)) + smul (ρ k) H
      let zd := r * x ^ d - ∑ k ∈ Finset.range d, ρ k * x ^ k
      (∑ i ∈ Finset.range N, smul (P_poly i) (C i)) -
        (∑ k ∈ Finset.range d, smul (x ^ k) (D k)) = smul zd H) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ a : F, smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ k ∈ Finset.range M, smul (f k) P) = smul (∑ k ∈ Finset.range M, f k) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (a : F) (M : ℕ) (g : ℕ → Gp),
      smul a (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, smul a (g i) := by
    intro a M g
    induction M with
    | zero => simp [hzeroR]
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hsum_comm : ∀ (A B : ℕ) (f : ℕ → ℕ → Gp),
      (∑ k ∈ Finset.range A, ∑ i ∈ Finset.range B, f k i) =
      (∑ i ∈ Finset.range B, ∑ k ∈ Finset.range A, f k i) := by
    intro A B f
    induction A with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]
  constructor
  · intro b r a s t x G H Cl Ca Cb f za zb
    have h1 : smul x Cl + Ca = smul f G + smul za H := by
      dsimp only [Cl, Ca, f, za]
      rw [haddR, ← hmul, ← hmul]
      have hre : (smul (x * b) G + smul (x * r) H) + (smul a G + smul s H) =
          (smul (x * b) G + smul a G) + (smul (x * r) H + smul s H) := by abel
      rw [hre, ← haddL, ← haddL]
      have hG : x * b + a = b * x + a := by ring
      have hH : x * r + s = r * x + s := by ring
      rw [hG, hH]
    have h2 : smul (x - f) Cl + Cb = smul (x * b * (1 - b)) G + smul zb H := by
      dsimp only [Cl, Cb, f, zb]
      rw [haddR, ← hmul, ← hmul]
      have hre : (smul ((x - (b * x + a)) * b) G + smul ((x - (b * x + a)) * r) H) +
          (smul (a * b) G + smul t H) =
          (smul ((x - (b * x + a)) * b) G + smul (a * b) G) +
          (smul ((x - (b * x + a)) * r) H + smul t H) := by abel
      rw [hre, ← haddL, ← haddL]
      have hG : (x - (b * x + a)) * b + a * b = x * b * (1 - b) := by ring
      have hH : (x - (b * x + a)) * r + t = r * (x - (b * x + a)) + t := by ring
      rw [hG, hH]
    refine ⟨h1, h2, fun hbit => ⟨?_, ?_⟩⟩
    · rw [h2, mul_assoc, hbit, mul_zero, hzeroL, zero_add]
    · dsimp only [f]
      have hpoly : (b * x + a) * (x - (b * x + a)) =
          (b * (1 - b)) * x ^ 2 + (a * (1 - 2 * b)) * x - a ^ 2 := by ring
      rw [hpoly, hbit, zero_mul, zero_add]
  · intro N d l C r x H p ρ hl hCl P_poly D zd
    have hLHS : (∑ i ∈ Finset.range N, smul (P_poly i) (C i)) =
        smul (r * x ^ d) H +
        ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range d, smul (p i k * x ^ k) (C i) := by
      dsimp only [P_poly]
      have hsplit : (∑ i ∈ Finset.range N,
          smul ((if i = l then x ^ d else 0) + ∑ k ∈ Finset.range d, p i k * x ^ k) (C i)) =
          (∑ i ∈ Finset.range N, smul (if i = l then x ^ d else 0) (C i)) +
          (∑ i ∈ Finset.range N, smul (∑ k ∈ Finset.range d, p i k * x ^ k) (C i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => haddL _ _ (C i)
      rw [hsplit]
      congr 1
      · have hite : (∑ i ∈ Finset.range N, smul (if i = l then x ^ d else 0) (C i)) =
            ∑ i ∈ Finset.range N, if i = l then smul (x ^ d) (C i) else 0 :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [hzeroL]
        rw [hite, Finset.sum_ite_eq' (Finset.range N) l, if_pos (Finset.mem_range.mpr hl),
          hCl, ← hmul, mul_comm]
      · exact Finset.sum_congr rfl fun i _ => (hsumL d (fun k => p i k * x ^ k) (C i)).symm
    have hRHS : (∑ k ∈ Finset.range d, smul (x ^ k) (D k)) =
        (∑ i ∈ Finset.range N, ∑ k ∈ Finset.range d, smul (p i k * x ^ k) (C i)) +
        smul (∑ k ∈ Finset.range d, ρ k * x ^ k) H := by
      dsimp only [D]
      have hsplit : (∑ k ∈ Finset.range d,
          smul (x ^ k) ((∑ i ∈ Finset.range N, smul (p i k) (C i)) + smul (ρ k) H)) =
          (∑ k ∈ Finset.range d, ∑ i ∈ Finset.range N, smul (p i k * x ^ k) (C i)) +
          (∑ k ∈ Finset.range d, smul (ρ k * x ^ k) H) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [haddR, hsumR, ← hmul, mul_comm (x ^ k) (ρ k)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [← hmul, mul_comm (x ^ k) (p i k)]
      rw [hsplit, hsum_comm, hsumL]
    rw [hLHS, hRHS]
    dsimp only [zd]
    rw [hsubL]
    abel

end B99G_2
