import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B102G_1

def countUpTo : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, a, k => countUpTo m a k + if a m = k then 1 else 0

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Lasso` (Setty-Thaler-Wahby, EUROCRYPT 2024) Decomposable Subtable Lookup &
    Arbitrary-Length `m`-Read Offline Memory-Checking Grand-Product Identity Theorem. -/
theorem lasso_decomposition_lookup
    {F : Type*} [CommRing F] :
    (∀ (m c : ℕ) (eq w : ℕ → F) (T : ℕ → F) (Tj : ℕ → ℕ → F) (a : ℕ → ℕ) (subIdx : ℕ → ℕ → ℕ),
      (∀ idx, T idx = ∑ j ∈ Finset.range c, w j * Tj j (subIdx j idx)) →
      (∑ i ∈ Finset.range m, eq i * T (a i)) =
        ∑ j ∈ Finset.range c, w j * (∑ i ∈ Finset.range m, eq i * Tj j (subIdx j (a i)))) ∧
    (∀ (N m : ℕ) (T : ℕ → F) (h : ℕ → F → ℕ → F) (a : ℕ → ℕ),
      (∀ i < m, a i < N) →
      (∏ k ∈ Finset.range N, h k (T k) 0) *
        (∏ i ∈ Finset.range m, h (a i) (T (a i)) (countUpTo i a (a i) + 1)) =
      (∏ i ∈ Finset.range m, h (a i) (T (a i)) (countUpTo i a (a i))) *
        (∏ k ∈ Finset.range N, h k (T k) (countUpTo m a k))) := by
  constructor
  · intro m c eq w T Tj a subIdx hdecomp
    have h1 : (∑ i ∈ Finset.range m, eq i * T (a i)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range c, w j * (eq i * Tj j (subIdx j (a i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdecomp (a i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, sum_range_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  · intro N m
    induction m with
    | zero =>
      intro T h a _
      simp [countUpTo]
    | succ k ih =>
      intro T h a ha
      have ha_prev : ∀ i < k, a i < N := fun i hi => ha i (Nat.lt_succ_of_lt hi)
      have hak : a k ∈ Finset.range N := Finset.mem_range.mpr (ha k (Nat.lt_succ_self k))
      have hih := ih T h a ha_prev
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hfin_next : (∏ j ∈ Finset.range N, h j (T j) (countUpTo (k + 1) a j)) =
          h (a k) (T (a k)) (countUpTo k a (a k) + 1) *
          ∏ j ∈ (Finset.range N).erase (a k), h j (T j) (countUpTo k a j) := by
        rw [← Finset.mul_prod_erase (Finset.range N) _ hak]
        congr 1
        · dsimp only [countUpTo]; rw [if_pos rfl]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : a k ≠ j := (Finset.mem_erase.mp hj).1.symm
          dsimp only [countUpTo]; rw [if_neg hne, add_zero]
      have hfin_prev : (∏ j ∈ Finset.range N, h j (T j) (countUpTo k a j)) =
          h (a k) (T (a k)) (countUpTo k a (a k)) *
          ∏ j ∈ (Finset.range N).erase (a k), h j (T j) (countUpTo k a j) :=
        (Finset.mul_prod_erase (Finset.range N) _ hak).symm
      rw [hfin_next]
      calc (∏ j ∈ Finset.range N, h j (T j) 0) *
              ((∏ i ∈ Finset.range k, h (a i) (T (a i)) (countUpTo i a (a i) + 1)) *
                h (a k) (T (a k)) (countUpTo k a (a k) + 1))
          = ((∏ j ∈ Finset.range N, h j (T j) 0) *
              ∏ i ∈ Finset.range k, h (a i) (T (a i)) (countUpTo i a (a i) + 1)) *
              h (a k) (T (a k)) (countUpTo k a (a k) + 1) := by ring
        _ = ((∏ i ∈ Finset.range k, h (a i) (T (a i)) (countUpTo i a (a i))) *
              ∏ j ∈ Finset.range N, h j (T j) (countUpTo k a j)) *
              h (a k) (T (a k)) (countUpTo k a (a k) + 1) := by rw [hih]
        _ = (∏ i ∈ Finset.range k, h (a i) (T (a i)) (countUpTo i a (a i))) *
              h (a k) (T (a k)) (countUpTo k a (a k)) *
              (h (a k) (T (a k)) (countUpTo k a (a k) + 1) *
                ∏ j ∈ (Finset.range N).erase (a k), h j (T j) (countUpTo k a j)) := by
            rw [hfin_prev]; ring

end B102G_1
