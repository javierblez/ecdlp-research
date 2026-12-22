import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B72G_1

open Finset

def treeProd {F : Type*} [CommRing F] : ℕ → (ℕ → F) → ℕ → F
  | 0, f, i => f i
  | d + 1, f, i => treeProd d f (2 * i) * treeProd d f (2 * i + 1)

def eqKernel {F : Type*} [CommRing F] : ℕ → (ℕ → F) → ℕ → F
  | 0, _, _ => 1
  | n + 1, r, i =>
      if i < 2 ^ n then
        (1 - r n) * eqKernel n r i
      else
        r n * eqKernel n r (i - 2 ^ n)

def bitVec {F : Type*} [CommRing F] (j k : ℕ) : F :=
  if (j / 2 ^ k) % 2 = 1 then 1 else 0

private theorem treeProd_eq_prod {F : Type*} [CommRing F] (d : ℕ) (f : ℕ → F) :
    ∀ i : ℕ, treeProd d f i = ∏ j ∈ Finset.range (2 ^ d), f (i * 2 ^ d + j) := by
  induction d with
  | zero =>
    intro i; simp [treeProd]
  | succ d ih =>
    intro i
    simp only [treeProd]
    rw [ih (2 * i), ih (2 * i + 1)]
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [h2, Finset.prod_range_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; ring
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; ring

private theorem eqKernel_sum_one {F : Type*} [CommRing F] (n : ℕ) (r : ℕ → F) :
    ∑ i ∈ Finset.range (2 ^ n), eqKernel n r i = 1 := by
  induction n with
  | zero => simp [eqKernel]
  | succ n ih =>
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [h2, Finset.sum_range_add]
    have hL : ∑ i ∈ Finset.range (2 ^ n), eqKernel (n + 1) r i =
        (1 - r n) * ∑ i ∈ Finset.range (2 ^ n), eqKernel n r i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < 2 ^ n := Finset.mem_range.mp hi
      simp [eqKernel, hilt]
    have hR : ∑ i ∈ Finset.range (2 ^ n), eqKernel (n + 1) r (2 ^ n + i) =
        r n * ∑ i ∈ Finset.range (2 ^ n), eqKernel n r i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hge : ¬ (2 ^ n + i < 2 ^ n) := by omega
      have hsub : 2 ^ n + i - 2 ^ n = i := by omega
      simp [eqKernel, hge, hsub]
    rw [hL, hR, ih]; ring

private theorem eqKernel_kronecker {F : Type*} [CommRing F] (n : ℕ) :
    ∀ i j : ℕ, i < 2 ^ n → j < 2 ^ n →
      eqKernel n (bitVec (F := F) j) i = if i = j then (1 : F) else 0 := by
  induction n with
  | zero =>
    intro i j hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [eqKernel]
  | succ n ih =>
    intro i j hi hj
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    by_cases hjL : j < 2 ^ n
    · have hbit : bitVec (F := F) j n = 0 := by
        unfold bitVec
        have hd : j / 2 ^ n = 0 := Nat.div_eq_of_lt hjL
        simp [hd]
      by_cases hiL : i < 2 ^ n
      · simp only [eqKernel, hiL, ↓reduceIte]
        rw [hbit, sub_zero, one_mul]
        exact ih i j hiL hjL
      · simp only [eqKernel, hiL, ↓reduceIte]
        rw [hbit, zero_mul]
        have hne : i ≠ j := by omega
        simp [hne]
    · have hbit : bitVec (F := F) j n = 1 := by
        unfold bitVec
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have h1le : 1 * 2 ^ n ≤ j := by omega
        have hlt2 : j < (1 + 1) * 2 ^ n := by omega
        have hd : j / 2 ^ n = 1 := Nat.div_eq_of_lt_le h1le hlt2
        simp [hd]
      by_cases hiL : i < 2 ^ n
      · simp only [eqKernel, hiL, ↓reduceIte]
        rw [hbit, sub_self, zero_mul]
        have hne : i ≠ j := by omega
        simp [hne]
      · simp only [eqKernel, hiL, ↓reduceIte]
        rw [hbit, one_mul]
        have hi' : i - 2 ^ n < 2 ^ n := by omega
        have hj' : j - 2 ^ n < 2 ^ n := by omega
        have hbit_eq : ∀ k < n, bitVec (F := F) j k = bitVec (F := F) (j - 2 ^ n) k := by
          intro k hk
          unfold bitVec
          have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
          have h2div : 2 ∣ 2 ^ (n - k) := by
            have hm : n - k = (n - k - 1) + 1 := by omega
            rw [hm, pow_succ]; exact ⟨2 ^ (n - k - 1), by ring⟩
          obtain ⟨m, hm⟩ := h2div
          have hj_eq : j = (j - 2 ^ n) + 2 ^ k * (2 * m) := by
            have : 2 ^ n = 2 ^ k * (2 * m) := by rw [hpow, hm]
            omega
          have hdiv : j / 2 ^ k = (j - 2 ^ n) / 2 ^ k + 2 * m := by
            have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
            conv_lhs => rw [hj_eq]
            rw [Nat.add_mul_div_left _ _ hpk]
          rw [hdiv, Nat.add_mul_mod_self_left]
        have heq_rec : ∀ m (r1 r2 : ℕ → F) (x : ℕ),
            (∀ k < m, r1 k = r2 k) → eqKernel m r1 x = eqKernel m r2 x := by
          intro m
          induction m with
          | zero => intro _ _ _ _; rfl
          | succ m ihm =>
            intro r1 r2 x hrr
            simp only [eqKernel]
            rw [hrr m (Nat.lt_succ_self m)]
            split_ifs
            · rw [ihm r1 r2 x (fun k hk => hrr k (Nat.lt_succ_of_lt hk))]
            · rw [ihm r1 r2 (x - 2 ^ m) (fun k hk => hrr k (Nat.lt_succ_of_lt hk))]
        rw [heq_rec n (bitVec (F := F) j) (bitVec (F := F) (j - 2 ^ n)) (i - 2 ^ n) hbit_eq]
        rw [ih (i - 2 ^ n) (j - 2 ^ n) hi' hj']
        by_cases hsub : i - 2 ^ n = j - 2 ^ n
        · have hij : i = j := by omega
          simp [hsub, hij]
        · have hij : i ≠ j := by omega
          simp [hsub, hij]

/-- `HyperPlonk` (Chen-Bünz-Boneh-Zhang, EUROCRYPT 2023) Binary-Tree `ProdCheck` Collapse,
    Degree-2 Witness Soundness & Arbitrary-`n` Multilinear `ZeroCheck` Equivalence Theorem. -/
theorem hyperplonk_prodcheck_zerocheck {F : Type*} [CommRing F] :
    (∀ (n : ℕ) (f : ℕ → F), treeProd n f 0 = ∏ j ∈ Finset.range (2 ^ n), f j) ∧
    (∀ (n : ℕ) (f : ℕ → F) (v : ℕ → ℕ → F),
      (∀ i < 2 ^ n, v 0 i = f i) →
      (∀ d < n, ∀ i < 2 ^ (n - 1 - d), v (d + 1) i = v d (2 * i) * v d (2 * i + 1)) →
      v n 0 = ∏ j ∈ Finset.range (2 ^ n), f j) ∧
    (∀ (n : ℕ) (r : ℕ → F), ∑ i ∈ Finset.range (2 ^ n), eqKernel n r i = 1) ∧
    (∀ (n : ℕ) (g : ℕ → F),
      (∀ i < 2 ^ n, g i = 0) ↔
      (∀ r : ℕ → F, ∑ i ∈ Finset.range (2 ^ n), eqKernel n r i * g i = 0)) := by
  have htop : ∀ (n : ℕ) (f : ℕ → F), treeProd n f 0 = ∏ j ∈ Finset.range (2 ^ n), f j := by
    intro n f; simpa using treeProd_eq_prod n f 0
  have hsound : ∀ (n : ℕ) (f : ℕ → F) (v : ℕ → ℕ → F),
      (∀ i < 2 ^ n, v 0 i = f i) →
      (∀ d < n, ∀ i < 2 ^ (n - 1 - d), v (d + 1) i = v d (2 * i) * v d (2 * i + 1)) →
      v n 0 = ∏ j ∈ Finset.range (2 ^ n), f j := by
    intro n f v hv0 hvstep
    have hinv : ∀ d, d ≤ n → ∀ i < 2 ^ (n - d), v d i = treeProd d f i := by
      intro d
      induction d with
      | zero =>
        intro _ i hi
        simp only [Nat.sub_zero] at hi
        exact hv0 i hi
      | succ d ih =>
        intro hd i hi
        have hdn : d < n := by omega
        have hi' : i < 2 ^ (n - 1 - d) := by
          have : n - (d + 1) = n - 1 - d := by omega
          rwa [← this]
        have hpow : 2 ^ (n - d) = 2 * 2 ^ (n - 1 - d) := by
          have : n - d = (n - 1 - d) + 1 := by omega
          rw [this, pow_succ]; ring
        have h2i : 2 * i < 2 ^ (n - d) := by omega
        have h2i1 : 2 * i + 1 < 2 ^ (n - d) := by omega
        rw [hvstep d hdn i hi', ih (by omega) (2 * i) h2i, ih (by omega) (2 * i + 1) h2i1]
        rfl
    have h0 : 0 < 2 ^ (n - n) := by simp
    rw [hinv n (le_refl n) 0 h0, htop n f]
  have hzero : ∀ (n : ℕ) (g : ℕ → F),
      (∀ i < 2 ^ n, g i = 0) ↔
      (∀ r : ℕ → F, ∑ i ∈ Finset.range (2 ^ n), eqKernel n r i * g i = 0) := by
    intro n g
    constructor
    · intro hg r
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hg i (Finset.mem_range.mp hi), mul_zero]
    · intro hsum j hj
      have h := hsum (bitVec j)
      have heval : ∑ i ∈ Finset.range (2 ^ n), eqKernel n (bitVec j) i * g i = g j := by
        have hrew : ∑ i ∈ Finset.range (2 ^ n), eqKernel n (bitVec j) i * g i =
            ∑ i ∈ Finset.range (2 ^ n), if i = j then g i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [eqKernel_kronecker n i j (Finset.mem_range.mp hi) hj]
          split_ifs <;> ring
        rw [hrew, Finset.sum_ite_eq' (Finset.range (2 ^ n)) j g]
        simp [Finset.mem_range.mpr hj]
      rwa [heval] at h
  exact ⟨htop, hsound, eqKernel_sum_one, hzero⟩

end B72G_1
