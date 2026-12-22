import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B80G_2

def boolBit {F : Type*} [CommRing F] (idx b : ℕ) : F :=
  if (idx / 2 ^ b) % 2 = 1 then 1 else 0

def eqPoly {F : Type*} [CommRing F] (n : ℕ) (x y : ℕ → F) : F :=
  ∏ b ∈ Finset.range n, (x b * y b + (1 - x b) * (1 - y b))

def mleEval {F : Type*} [CommRing F] (n : ℕ) (f : ℕ → F) (r : ℕ → F) : F :=
  ∑ i ∈ Finset.range (2 ^ n), f i * eqPoly n (boolBit i) r

def gkrLayerVal {F : Type*} [CommRing F] (n : ℕ) (addW mulW : ℕ → ℕ → ℕ → F) (vCur : ℕ → F) (g : ℕ) : F :=
  ∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
    (addW g x y * (vCur x + vCur y) + mulW g x y * (vCur x * vCur y))

def wireHat {F : Type*} [CommRing F] (m : ℕ) (W : ℕ → ℕ → ℕ → F) (g_r : ℕ → F) (x y : ℕ) : F :=
  ∑ g ∈ Finset.range (2 ^ m), W g x y * eqPoly m (boolBit g) g_r

def linePt {F : Type*} [CommRing F] (b c : ℕ → F) (t : F) (k : ℕ) : F :=
  (1 - t) * b k + t * c k

/-- `GKR` / `Libra` (STOC 2008 / CRYPTO 2019) Layered-Circuit Multilinear Wiring Sumcheck Theorem:
    Boolean Kronecker Delta, Exact MLE Interpolation, Layer-to-Layer Wiring Sumcheck & Line Collapse. -/
theorem gkr_libra_wiring_sumcheck {F : Type*} [CommRing F] :
    (∀ (n i j : ℕ), i < 2 ^ n → j < 2 ^ n →
      eqPoly (F := F) n (boolBit i) (boolBit j) = if i = j then 1 else 0) ∧
    (∀ (n j : ℕ) (f : ℕ → F), j < 2 ^ n →
      mleEval n f (boolBit j) = f j) ∧
    (∀ (m n : ℕ) (addW mulW : ℕ → ℕ → ℕ → F) (vCur : ℕ → F) (g_r : ℕ → F),
      mleEval m (gkrLayerVal n addW mulW vCur) g_r =
        ∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
          (wireHat m addW g_r x y * (vCur x + vCur y) + wireHat m mulW g_r x y * (vCur x * vCur y))) ∧
    (∀ (n : ℕ) (vCur b c : ℕ → F) (α β : F),
      let q := fun t => mleEval n vCur (linePt b c t)
      q 0 = mleEval n vCur b ∧ q 1 = mleEval n vCur c ∧
      α * q 0 + β * q 1 = α * mleEval n vCur b + β * mleEval n vCur c) := by
  have heq : ∀ (n i j : ℕ), i < 2 ^ n → j < 2 ^ n →
      eqPoly (F := F) n (boolBit i) (boolBit j) = if i = j then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro i j hi hj
      have hi0 : i = 0 := by simpa using hi
      have hj0 : j = 0 := by simpa using hj
      subst hi0; subst hj0
      unfold eqPoly; simp
    | succ k ih =>
      intro i j hi hj
      unfold eqPoly
      rw [Finset.prod_range_succ']
      have hshift : ∀ (m b : ℕ), boolBit (F := F) m (b + 1) = boolBit (m / 2) b := by
        intro m b
        unfold boolBit
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hprod : (∏ b ∈ Finset.range k,
          (boolBit (F := F) i (b + 1) * boolBit j (b + 1) +
           (1 - boolBit i (b + 1)) * (1 - boolBit j (b + 1)))) =
          eqPoly (F := F) k (boolBit (i / 2)) (boolBit (j / 2)) := by
        unfold eqPoly
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [hshift i b, hshift j b]
      rw [hprod]
      have hi2 : i / 2 < 2 ^ k := by rw [pow_succ'] at hi; omega
      have hj2 : j / 2 < 2 ^ k := by rw [pow_succ'] at hj; omega
      rw [ih (i / 2) (j / 2) hi2 hj2]
      have hb0 : ∀ m : ℕ, boolBit (F := F) m 0 = if m % 2 = 1 then 1 else 0 := by
        intro m; unfold boolBit; simp
      rw [hb0 i, hb0 j]
      by_cases hmi : i % 2 = 1 <;> by_cases hmj : j % 2 = 1
      · simp only [hmi, hmj, ↓reduceIte]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        by_cases hq : i / 2 = j / 2
        · have hij : i = j := hiff.mp hq
          simp [hij]
        · have hij : i ≠ j := fun h => hq (hiff.mpr h)
          simp [hq, hij]
      · simp only [hmi, hmj, ↓reduceIte]
        have hij : i ≠ j := by omega
        simp [hij]
      · simp only [hmi, hmj, ↓reduceIte]
        have hij : i ≠ j := by omega
        simp [hij]
      · simp only [hmi, hmj, ↓reduceIte]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        by_cases hq : i / 2 = j / 2
        · have hij : i = j := hiff.mp hq
          simp [hij]
        · have hij : i ≠ j := fun h => hq (hiff.mpr h)
          simp [hq, hij]
  have hmle : ∀ (n j : ℕ) (f : ℕ → F), j < 2 ^ n → mleEval n f (boolBit j) = f j := by
    intro n j f hj
    unfold mleEval
    have hcongr : (∑ i ∈ Finset.range (2 ^ n), f i * eqPoly n (boolBit i) (boolBit j)) =
        ∑ i ∈ Finset.range (2 ^ n), if i = j then f i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [heq n i j (Finset.mem_range.mp hi) hj]
      by_cases hij : i = j <;> simp [hij]
    rw [hcongr]
    simp [Finset.sum_ite_eq', Finset.mem_range.mpr hj]
  have hgkr : ∀ (m n : ℕ) (addW mulW : ℕ → ℕ → ℕ → F) (vCur : ℕ → F) (g_r : ℕ → F),
      mleEval m (gkrLayerVal n addW mulW vCur) g_r =
        ∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
          (wireHat m addW g_r x y * (vCur x + vCur y) + wireHat m mulW g_r x y * (vCur x * vCur y)) := by
    intro m n addW mulW vCur g_r
    unfold mleEval gkrLayerVal wireHat
    have hlhs : (∑ g ∈ Finset.range (2 ^ m),
        (∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
          (addW g x y * (vCur x + vCur y) + mulW g x y * (vCur x * vCur y))) * eqPoly m (boolBit g) g_r) =
        ∑ g ∈ Finset.range (2 ^ m), ∑ x ∈ Finset.range (2 ^ n), ∑ y ∈ Finset.range (2 ^ n),
          (addW g x y * eqPoly m (boolBit g) g_r * (vCur x + vCur y) +
           mulW g x y * eqPoly m (boolBit g) g_r * (vCur x * vCur y)) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    have hsum_comm : ∀ (a b : ℕ) (f : ℕ → ℕ → F),
        (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f i j) =
        ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, f i j := by
      intro a b f
      induction a with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ]
    rw [hlhs, hsum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have hline : ∀ (n : ℕ) (vCur b c : ℕ → F) (α β : F),
      let q := fun t => mleEval n vCur (linePt b c t)
      q 0 = mleEval n vCur b ∧ q 1 = mleEval n vCur c ∧
      α * q 0 + β * q 1 = α * mleEval n vCur b + β * mleEval n vCur c := by
    intro n vCur b c α β q
    have h0 : linePt b c 0 = b := by funext k; unfold linePt; ring
    have h1 : linePt b c 1 = c := by funext k; unfold linePt; ring
    have hq0 : q 0 = mleEval n vCur b := by dsimp only [q]; rw [h0]
    have hq1 : q 1 = mleEval n vCur c := by dsimp only [q]; rw [h1]
    exact ⟨hq0, hq1, by rw [hq0, hq1]⟩
  exact ⟨heq, hmle, hgkr, hline⟩

end B80G_2
