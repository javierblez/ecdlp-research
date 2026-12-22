import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B73G_2

open Finset

def encRow {F : Type*} [CommRing F] (G : ℕ → ℕ → F) (n : ℕ) (v : ℕ → F) (c : ℕ) : F :=
  ∑ j ∈ Finset.range n, v j * G j c

def encMat {F : Type*} [CommRing F] (G : ℕ → ℕ → F) (n : ℕ) (U : ℕ → ℕ → F) (r c : ℕ) : F :=
  encRow G n (U r) c

def foldRows {F : Type*} [CommRing F] (m : ℕ) (a : ℕ → F) (U : ℕ → ℕ → F) (j : ℕ) : F :=
  ∑ r ∈ Finset.range m, a r * U r j

def tensorInner {F : Type*} [CommRing F] (m n : ℕ) (qL qR : ℕ → F) (U : ℕ → ℕ → F) : F :=
  ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, qL r * qR j * U r j

private theorem sum_range_comm {F : Type*} [CommRing F] (a b : ℕ) (g : ℕ → ℕ → F) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g i j) =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, g i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ]

/-- `Brakedown` / `Ligero` (CCS 2017 / CRYPTO 2023) Linear-Code Matrix Commitment:
    Row-Combination Encoding Homomorphism, Tensor-Product Evaluation Reduction & Batched `L`-Matrix Folding. -/
theorem brakedown_ligero_matrix_pcs {F : Type*} [CommRing F] :
    (∀ (G : ℕ → ℕ → F) (m n : ℕ) (a : ℕ → F) (U : ℕ → ℕ → F) (c : ℕ),
      encRow G n (foldRows m a U) c = ∑ r ∈ Finset.range m, a r * encMat G n U r c) ∧
    (∀ (m n : ℕ) (qL qR : ℕ → F) (U : ℕ → ℕ → F),
      tensorInner m n qL qR U = ∑ j ∈ Finset.range n, foldRows m qL U j * qR j) ∧
    (∀ (G : ℕ → ℕ → F) (L m n : ℕ) (γ : F) (a : ℕ → F) (Ufam : ℕ → ℕ → ℕ → F) (c : ℕ),
      encRow G n (fun j => ∑ l ∈ Finset.range L, γ ^ l * foldRows m a (Ufam l) j) c =
        ∑ l ∈ Finset.range L, γ ^ l * ∑ r ∈ Finset.range m, a r * encMat G n (Ufam l) r c) ∧
    (∀ (L m n : ℕ) (γ : F) (qL qR : ℕ → F) (Ufam : ℕ → ℕ → ℕ → F),
      (∑ l ∈ Finset.range L, γ ^ l * tensorInner m n qL qR (Ufam l)) =
        ∑ j ∈ Finset.range n,
          (∑ l ∈ Finset.range L, γ ^ l * foldRows m qL (Ufam l) j) * qR j) := by
  have hhom : ∀ (G : ℕ → ℕ → F) (m n : ℕ) (a : ℕ → F) (U : ℕ → ℕ → F) (c : ℕ),
      encRow G n (foldRows m a U) c = ∑ r ∈ Finset.range m, a r * encMat G n U r c := by
    intro G m n a U c
    unfold encMat encRow foldRows
    have hL : ∑ j ∈ Finset.range n, (∑ r ∈ Finset.range m, a r * U r j) * G j c =
        ∑ j ∈ Finset.range n, ∑ r ∈ Finset.range m, a r * (U r j * G j c) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hL, sum_range_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
  have htensor : ∀ (m n : ℕ) (qL qR : ℕ → F) (U : ℕ → ℕ → F),
      tensorInner m n qL qR U = ∑ j ∈ Finset.range n, foldRows m qL U j * qR j := by
    intro m n qL qR U
    unfold tensorInner foldRows
    rw [sum_range_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hbatch_enc : ∀ (G : ℕ → ℕ → F) (L m n : ℕ) (γ : F) (a : ℕ → F) (Ufam : ℕ → ℕ → ℕ → F) (c : ℕ),
      encRow G n (fun j => ∑ l ∈ Finset.range L, γ ^ l * foldRows m a (Ufam l) j) c =
        ∑ l ∈ Finset.range L, γ ^ l * ∑ r ∈ Finset.range m, a r * encMat G n (Ufam l) r c := by
    intro G L m n γ a Ufam c
    unfold encRow
    have h1 : ∑ j ∈ Finset.range n, (∑ l ∈ Finset.range L, γ ^ l * foldRows m a (Ufam l) j) * G j c =
        ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range L, γ ^ l * (foldRows m a (Ufam l) j * G j c) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, sum_range_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact hhom G m n a (Ufam l) c
  have hbatch_eval : ∀ (L m n : ℕ) (γ : F) (qL qR : ℕ → F) (Ufam : ℕ → ℕ → ℕ → F),
      (∑ l ∈ Finset.range L, γ ^ l * tensorInner m n qL qR (Ufam l)) =
        ∑ j ∈ Finset.range n,
          (∑ l ∈ Finset.range L, γ ^ l * foldRows m qL (Ufam l) j) * qR j := by
    intro L m n γ qL qR Ufam
    have h1 : ∑ l ∈ Finset.range L, γ ^ l * tensorInner m n qL qR (Ufam l) =
        ∑ l ∈ Finset.range L, ∑ j ∈ Finset.range n, γ ^ l * (foldRows m qL (Ufam l) j * qR j) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [htensor m n qL qR (Ufam l), Finset.mul_sum]
    rw [h1, sum_range_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  exact ⟨hhom, htensor, hbatch_enc, hbatch_eval⟩

end B73G_2
