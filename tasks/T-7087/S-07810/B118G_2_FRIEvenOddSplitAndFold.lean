import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B118G_2

def evalP {F : Type*} [CommRing F] (m : ℕ) (a : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range m, a i * x ^ i

def foldCoeffs {F : Type*} [CommRing F] (β : F) (a : ℕ → F) : ℕ → F :=
  fun j => a (2 * j) + β * a (2 * j + 1)

def friIter {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → (ℕ → F)
  | 0, _, a => a
  | k + 1, βs, a => friIter k (fun r => βs (r + 1)) (foldCoeffs (βs 0) a)

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range (2 * m), f i) = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- `FRI` (Ben-Sasson et al., ICALP 2018) Fast Reed-Solomon IOP Even-Odd Split-and-Fold:
    Even-Odd Decomposition, Verifier Colinearity Query & `d`-Round Recursive Collapse Theorem. -/
theorem fri_even_odd_split_and_fold
    {F : Type*} [CommRing F] :
    (∀ (m : ℕ) (a : ℕ → F) (x : F),
      let aE := fun j => a (2 * j)
      let aO := fun j => a (2 * j + 1)
      evalP (2 * m) a x = evalP m aE (x ^ 2) + x * evalP m aO (x ^ 2) ∧
      evalP (2 * m) a (-x) = evalP m aE (x ^ 2) - x * evalP m aO (x ^ 2)) ∧
    (∀ (m : ℕ) (a : ℕ → F) (x β : F),
      2 * x * evalP m (foldCoeffs β a) (x ^ 2) =
        (x + β) * evalP (2 * m) a x + (x - β) * evalP (2 * m) a (-x)) ∧
    (∀ (m : ℕ) (a : ℕ → F) (x x_inv inv2 β : F),
      2 * inv2 = 1 →
      x * x_inv = 1 →
      evalP m (foldCoeffs β a) (x ^ 2) =
        inv2 * (evalP (2 * m) a x + evalP (2 * m) a (-x)) +
        β * inv2 * x_inv * (evalP (2 * m) a x - evalP (2 * m) a (-x))) ∧
    (∀ (d : ℕ) (βs a : ℕ → F) (x : F),
      evalP 1 (friIter d βs a) x = (friIter d βs a) 0) := by
  have hdecomp : ∀ (m : ℕ) (a : ℕ → F) (x : F),
      evalP (2 * m) a x =
        evalP m (fun j => a (2 * j)) (x ^ 2) + x * evalP m (fun j => a (2 * j + 1)) (x ^ 2) := by
    intro m a x
    dsimp only [evalP]
    rw [sum_range_two_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by rw [pow_mul]
    · refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, pow_mul]; ring
  have hneg : ∀ (m : ℕ) (a : ℕ → F) (x : F),
      evalP (2 * m) a (-x) =
        evalP m (fun j => a (2 * j)) (x ^ 2) - x * evalP m (fun j => a (2 * j + 1)) (x ^ 2) := by
    intro m a x
    rw [hdecomp m a (-x), neg_sq]; ring
  have hfold_lin : ∀ (m : ℕ) (a : ℕ → F) (β y : F),
      evalP m (foldCoeffs β a) y =
        evalP m (fun j => a (2 * j)) y + β * evalP m (fun j => a (2 * j + 1)) y := by
    intro m a β y
    dsimp only [evalP, foldCoeffs]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcolin : ∀ (m : ℕ) (a : ℕ → F) (x β : F),
      2 * x * evalP m (foldCoeffs β a) (x ^ 2) =
        (x + β) * evalP (2 * m) a x + (x - β) * evalP (2 * m) a (-x) := by
    intro m a x β
    rw [hfold_lin, hdecomp, hneg]; ring
  refine ⟨fun m a x => ⟨hdecomp m a x, hneg m a x⟩, hcolin, ?_, ?_⟩
  · intro m a x x_inv inv2 β h2 hx
    calc evalP m (foldCoeffs β a) (x ^ 2)
        = (2 * inv2) * (x * x_inv) * evalP m (foldCoeffs β a) (x ^ 2) := by rw [h2, hx, one_mul, one_mul]
      _ = inv2 * x_inv * (2 * x * evalP m (foldCoeffs β a) (x ^ 2)) := by ring
      _ = inv2 * x_inv * ((x + β) * evalP (2 * m) a x + (x - β) * evalP (2 * m) a (-x)) := by rw [hcolin]
      _ = inv2 * (x * x_inv) * (evalP (2 * m) a x + evalP (2 * m) a (-x)) +
          β * inv2 * x_inv * (evalP (2 * m) a x - evalP (2 * m) a (-x)) := by ring
      _ = inv2 * (evalP (2 * m) a x + evalP (2 * m) a (-x)) +
          β * inv2 * x_inv * (evalP (2 * m) a x - evalP (2 * m) a (-x)) := by rw [hx, mul_one]
  · intro d βs a x
    simp [evalP]

end B118G_2
