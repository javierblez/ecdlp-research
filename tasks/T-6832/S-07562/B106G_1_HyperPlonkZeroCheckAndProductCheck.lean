import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B106G_1

def treeVal {F : Type*} [CommRing F] : ℕ → (ℕ → F) → ℕ → F
  | 0, f, j => f j
  | k + 1, f, j => treeVal k f (2 * j) * treeVal k f (2 * j + 1)

private lemma prod_range_two_mul {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∏ i ∈ Finset.range (2 * m), f i) = ∏ j ∈ Finset.range m, (f (2 * j) * f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]

/-- `HyperPlonk` (EUROCRYPT 2023) Multilinear ZeroCheck, Binary-Tree ProductCheck Collapse &
    Copy-Constraint Transposition Invariance Theorem. -/
theorem hyperplonk_zerocheck_and_productcheck
    {F : Type*} [CommRing F] :
    (∀ (d : ℕ) (eq f g : ℕ → F),
      (∀ i < 2 ^ d, f i = g i) →
      (∑ i ∈ Finset.range (2 ^ d), eq i * (f i - g i)) = 0 ∧
      (∑ i ∈ Finset.range (2 ^ d), eq i * f i) = ∑ i ∈ Finset.range (2 ^ d), eq i * g i) ∧
    (∀ (d : ℕ) (f : ℕ → F),
      treeVal d f 0 = ∏ i ∈ Finset.range (2 ^ d), f i) ∧
    (∀ (d : ℕ) (f g h : ℕ → F),
      (∀ i < 2 ^ d, f i = h i * g i) →
      treeVal d f 0 = treeVal d h 0 * treeVal d g 0) ∧
    (∀ (N u v : ℕ) (f : ℕ → F),
      u < N → v < N → u ≠ v →
      let swap := fun i => if i = u then v else if i = v then u else i
      (∏ i ∈ Finset.range N, f (swap i)) = ∏ i ∈ Finset.range N, f i) := by
  have htree : ∀ (d : ℕ) (f : ℕ → F), treeVal d f 0 = ∏ i ∈ Finset.range (2 ^ d), f i := by
    intro d
    induction d with
    | zero => intro f; simp [treeVal]
    | succ k ih =>
      intro f
      have hlayer : ∀ (m : ℕ) (g : ℕ → F),
          treeVal (m + 1) g 0 = treeVal m (fun j => g (2 * j) * g (2 * j + 1)) 0 := by
        intro m
        induction m with
        | zero => intro g; rfl
        | succ r ihr =>
          intro g
          have hgen : ∀ (n : ℕ) (h : ℕ → F) (j : ℕ),
              treeVal (n + 1) h j = treeVal n (fun t => h (2 * t) * h (2 * t + 1)) j := by
            intro n
            induction n with
            | zero => intro h j; rfl
            | succ p ihp =>
              intro h j
              change treeVal (p + 1) h (2 * j) * treeVal (p + 1) h (2 * j + 1) =
                treeVal p (fun t => h (2 * t) * h (2 * t + 1)) (2 * j) *
                treeVal p (fun t => h (2 * t) * h (2 * t + 1)) (2 * j + 1)
              rw [ihp h (2 * j), ihp h (2 * j + 1)]
          exact hgen (r + 1) g 0
      rw [hlayer k f, ih (fun j => f (2 * j) * f (2 * j + 1))]
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h2, prod_range_two_mul]
  refine ⟨?_, htree, ?_, ?_⟩
  · intro d eq f g hfg
    constructor
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [hfg i (Finset.mem_range.mp hi), sub_self, mul_zero]
    · exact Finset.sum_congr rfl fun i hi => by rw [hfg i (Finset.mem_range.mp hi)]
  · intro d f g h hmul
    rw [htree d f, htree d h, htree d g, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => hmul i (Finset.mem_range.mp hi)
  · intro N u v f hu hv huv swap
    have hu_mem : u ∈ Finset.range N := Finset.mem_range.mpr hu
    have hv_mem : v ∈ (Finset.range N).erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_range.mpr hv⟩
    rw [← Finset.mul_prod_erase (Finset.range N) (fun i => f (swap i)) hu_mem,
      ← Finset.mul_prod_erase ((Finset.range N).erase u) (fun i => f (swap i)) hv_mem,
      ← Finset.mul_prod_erase (Finset.range N) f hu_mem,
      ← Finset.mul_prod_erase ((Finset.range N).erase u) f hv_mem]
    have hsu : swap u = v := by dsimp only [swap]; rw [if_pos rfl]
    have hsv : swap v = u := by dsimp only [swap]; rw [if_neg huv.symm, if_pos rfl]
    have hrest : (∏ i ∈ ((Finset.range N).erase u).erase v, f (swap i)) =
        ∏ i ∈ ((Finset.range N).erase u).erase v, f i :=
      Finset.prod_congr rfl fun i hi => by
        have hv' := (Finset.mem_erase.mp hi).1
        have hu' := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        dsimp only [swap]; rw [if_neg hu', if_neg hv']
    rw [hsu, hsv, hrest]; ring

end B106G_1
