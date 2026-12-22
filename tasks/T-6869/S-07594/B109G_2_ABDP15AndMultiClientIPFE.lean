import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B109G_2

/-- `ABDP15` (PKC 2015) DDH Inner-Product Functional Encryption & `Chotard et al.` (ASIACRYPT 2018)
    Multi-Client Decentralized `IPFE`: Vector Decryption, Homomorphism & Key Linearity Theorem. -/
theorem abdp15_and_multi_client_ipfe
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (n : ℕ) (s x y : ℕ → F) (r : F) (G : Gp),
      let ct0 := smul r G
      let ct := fun i => smul (r * s i + x i) G
      let sky := ∑ i ∈ Finset.range n, y i * s i
      (∑ i ∈ Finset.range n, smul (y i) (ct i)) - smul sky ct0 =
        smul (∑ i ∈ Finset.range n, y i * x i) G) ∧
    (∀ (n : ℕ) (s x x' y1 y2 : ℕ → F) (r1 r2 α β : F) (G : Gp),
      smul r1 G + smul r2 G = smul (r1 + r2) G ∧
      (∀ i, smul (r1 * s i + x i) G + smul (r2 * s i + x' i) G =
        smul ((r1 + r2) * s i + (x i + x' i)) G) ∧
      α * (∑ i ∈ Finset.range n, y1 i * s i) + β * (∑ i ∈ Finset.range n, y2 i * s i) =
        ∑ i ∈ Finset.range n, (α * y1 i + β * y2 i) * s i) ∧
    (∀ (n : ℕ) (s x y t : ℕ → F) (uL : F) (G : Gp),
      (∑ i ∈ Finset.range n, y i * t i) = 0 →
      let UL := smul uL G
      let ct := fun i => smul (s i * uL + x i) G + smul (t i) G
      let sky := ∑ i ∈ Finset.range n, y i * s i
      (∑ i ∈ Finset.range n, smul (y i) (ct i)) - smul sky UL =
        smul (∑ i ∈ Finset.range n, y i * x i) G) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (f i) P) = smul (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  refine ⟨?_, ?_, ?_⟩
  · intro n s x y r G ct0 ct sky
    have h1 : (∑ i ∈ Finset.range n, smul (y i) (ct i)) =
        smul (∑ i ∈ Finset.range n, y i * (r * s i + x i)) G := by
      rw [← hsumL]
      exact Finset.sum_congr rfl fun i _ => (hmul _ _ G).symm
    rw [h1]; dsimp only [ct0, sky]
    rw [← hmul, ← hsubL]
    congr 1
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · intro n s x x' y1 y2 r1 r2 α β G
    refine ⟨(haddL r1 r2 G).symm, fun i => ?_, ?_⟩
    · rw [← haddL]; congr 1; ring
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  · intro n s x y t uL G hpad UL ct sky
    have h1 : (∑ i ∈ Finset.range n, smul (y i) (ct i)) =
        smul (∑ i ∈ Finset.range n, y i * (s i * uL + x i + t i)) G := by
      rw [← hsumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [ct]; rw [← haddL, ← hmul]
    rw [h1]; dsimp only [UL, sky]
    rw [← hmul, ← hsubL]
    congr 1
    have hexp : (∑ i ∈ Finset.range n, y i * (s i * uL + x i + t i)) -
        (∑ i ∈ Finset.range n, y i * s i) * uL =
        (∑ i ∈ Finset.range n, y i * x i) + (∑ i ∈ Finset.range n, y i * t i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hpad, add_zero]

end B109G_2
