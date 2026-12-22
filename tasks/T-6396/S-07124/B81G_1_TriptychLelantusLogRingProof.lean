import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B81G_1

def digit (n idx j : ℕ) : ℕ :=
  (idx / n ^ j) % n

def kron {F : Type*} [CommRing F] (a b : ℕ) : F :=
  if a = b then 1 else 0

def tripF {F : Type*} [CommRing F] (n l : ℕ) (a : ℕ → ℕ → F) (j d : ℕ) (X : F) : F :=
  kron (digit n l j) d * X + a j d

def tripP {F : Type*} [CommRing F] (n m l : ℕ) (a : ℕ → ℕ → F) (k : ℕ) (X : F) : F :=
  ∏ j ∈ Finset.range m, tripF n l a j (digit n k j) X

/-- `Triptych` / `Lelantus` (FC 2020 / Jivanyan 2019) Logarithmic-Size `n^m` Ring-Membership Proof Theorem:
    Arbitrary-Radix Kronecker Delta, Tensor-Product Weight Sum `X^m` & `O(m)`-Commitment Ring Collapse. -/
theorem triptych_lelantus_log_ring_proof
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (n m k l : ℕ), 0 < n → k < n ^ m → l < n ^ m →
      (∏ j ∈ Finset.range m, kron (F := F) (digit n k j) (digit n l j)) = kron k l) ∧
    (∀ (n m l : ℕ) (a : ℕ → ℕ → F) (X : F), 0 < n → l < n ^ m →
      (∀ j, j < m → (∑ d ∈ Finset.range n, a j d) = 0) →
      (∑ k ∈ Finset.range (n ^ m), tripP n m l a k X) = X ^ m) ∧
    (∀ (n m l : ℕ) (sk x : F) (P : ℕ → F) (c : ℕ → ℕ → F) (ρ : ℕ → F) (G : Gp) (M : ℕ → Gp),
      l < n ^ m → M l = smul sk G →
      (∀ k, k < n ^ m → P k = kron k l * x ^ m + ∑ j ∈ Finset.range m, c k j * x ^ j) →
      let Y := fun j => (∑ k ∈ Finset.range (n ^ m), smul (c k j) (M k)) + smul (ρ j) G
      (∑ k ∈ Finset.range (n ^ m), smul (P k) (M k)) - (∑ j ∈ Finset.range m, smul (x ^ j) (Y j)) =
        smul (sk * x ^ m - ∑ j ∈ Finset.range m, ρ j * x ^ j) G) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ c : F, smul c 0 = 0 := fun c => by
    have h := haddR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul c 0) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (c : F) (P : Gp), smul (-c) P = -smul c P := fun c P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul a P - smul b P = smul (a - b) P := fun a b P => by
    rw [sub_eq_add_neg, sub_eq_add_neg, haddL, hnegL]
  have hsumL : ∀ (N : ℕ) (a : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range N, smul (a i) P) = smul (∑ i ∈ Finset.range N, a i) P := by
    intro N a P
    induction N with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (N : ℕ) (c : F) (P : ℕ → Gp),
      smul c (∑ i ∈ Finset.range N, P i) = ∑ i ∈ Finset.range N, smul c (P i) := by
    intro N c P
    induction N with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hsum_commG : ∀ (A B : ℕ) (f : ℕ → ℕ → Gp),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j := by
    intro A B f
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hdigit_shift : ∀ (n idx j : ℕ), digit n idx (j + 1) = digit n (idx / n) j := by
    intro n idx j
    unfold digit
    rw [pow_succ', Nat.div_div_eq_div_mul]
  have hdigit_zero : ∀ (n idx : ℕ), digit n idx 0 = idx % n := by
    intro n idx; unfold digit; simp
  have hkron_rad : ∀ (n m k l : ℕ), 0 < n → k < n ^ m → l < n ^ m →
      (∏ j ∈ Finset.range m, kron (F := F) (digit n k j) (digit n l j)) = kron k l := by
    intro n m
    induction m with
    | zero =>
      intro k l _ hk hl
      have hk0 : k = 0 := by simpa using hk
      have hl0 : l = 0 := by simpa using hl
      subst hk0; subst hl0
      unfold kron; simp
    | succ m ih =>
      intro k l hn hk hl
      rw [Finset.prod_range_succ']
      have hprod : (∏ j ∈ Finset.range m, kron (F := F) (digit n k (j + 1)) (digit n l (j + 1))) =
          ∏ j ∈ Finset.range m, kron (F := F) (digit n (k / n) j) (digit n (l / n) j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hdigit_shift, hdigit_shift]
      rw [hprod]
      have hkn : k / n < n ^ m := by
        rw [pow_succ'] at hk
        exact Nat.div_lt_of_lt_mul hk
      have hln : l / n < n ^ m := by
        rw [pow_succ'] at hl
        exact Nat.div_lt_of_lt_mul hl
      rw [ih (k / n) (l / n) hn hkn hln, hdigit_zero, hdigit_zero]
      unfold kron
      by_cases hmod : k % n = l % n
      · simp only [hmod, ↓reduceIte, mul_one]
        have hiff : k / n = l / n ↔ k = l := by
          constructor
          · intro hdiv
            have hk_eq := (Nat.div_add_mod k n).symm
            have hl_eq := (Nat.div_add_mod l n).symm
            rw [hk_eq, hl_eq, hdiv, hmod]
          · intro hkl; rw [hkl]
        by_cases hq : k / n = l / n
        · have hkl : k = l := hiff.mp hq; simp [hkl]
        · have hkl : k ≠ l := fun h => hq (hiff.mpr h); simp [hq, hkl]
      · simp only [hmod, ↓reduceIte, mul_zero]
        have hkl : k ≠ l := fun h => hmod (by rw [h])
        simp [hkl]
  have hsum_mul_split : ∀ (n M : ℕ) (f : ℕ → F),
      (∑ k ∈ Finset.range (n * M), f k) = ∑ q ∈ Finset.range M, ∑ r ∈ Finset.range n, f (r + n * q) := by
    intro n M f
    induction M with
    | zero => simp
    | succ M ih =>
      have hnm : n * (M + 1) = n * M + n := by ring
      rw [hnm, Finset.sum_range_add, Finset.sum_range_succ, ih]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [add_comm]
  have htensor : ∀ (n m : ℕ) (g : ℕ → ℕ → F), 0 < n →
      (∑ k ∈ Finset.range (n ^ m), ∏ j ∈ Finset.range m, g j (digit n k j)) =
      ∏ j ∈ Finset.range m, ∑ d ∈ Finset.range n, g j d := by
    intro n m
    induction m with
    | zero => intro g _; simp
    | succ m ih =>
      intro g hn
      rw [pow_succ', hsum_mul_split, Finset.prod_range_succ']
      have hinner : (∑ q ∈ Finset.range (n ^ m), ∑ r ∈ Finset.range n,
          ∏ j ∈ Finset.range (m + 1), g j (digit n (r + n * q) j)) =
          (∑ q ∈ Finset.range (n ^ m), ∏ j ∈ Finset.range m, g (j + 1) (digit n q j)) *
          (∑ d ∈ Finset.range n, g 0 d) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrn : r < n := Finset.mem_range.mp hr
        rw [Finset.prod_range_succ']
        have hd0 : digit n (r + n * q) 0 = r := by
          rw [hdigit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrn]
        have hdiv : (r + n * q) / n = q := by
          rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hrn, zero_add]
        rw [hd0]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hdigit_shift, hdiv]
      rw [hinner, ih (fun j d => g (j + 1) d) hn]
  have htrip_sum : ∀ (n m l : ℕ) (a : ℕ → ℕ → F) (X : F), 0 < n → l < n ^ m →
      (∀ j, j < m → (∑ d ∈ Finset.range n, a j d) = 0) →
      (∑ k ∈ Finset.range (n ^ m), tripP n m l a k X) = X ^ m := by
    intro n m l a X hn _ ha0
    unfold tripP
    rw [htensor n m (fun j d => tripF n l a j d X) hn]
    have hprod_eq : (∏ j ∈ Finset.range m, ∑ d ∈ Finset.range n, tripF n l a j d X) =
        ∏ _j ∈ Finset.range m, X := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      unfold tripF
      rw [Finset.sum_add_distrib, ha0 j hjm, add_zero, ← Finset.sum_mul]
      have hdl : digit n l j < n := Nat.mod_lt _ hn
      have hksum : (∑ d ∈ Finset.range n, kron (F := F) (digit n l j) d) = 1 := by
        unfold kron
        simp [Finset.sum_ite_eq, Finset.mem_range.mpr hdl]
      rw [hksum, one_mul]
    rw [hprod_eq, Finset.prod_const, Finset.card_range]
  have hcollapse : ∀ (n m l : ℕ) (sk x : F) (P : ℕ → F) (c : ℕ → ℕ → F) (ρ : ℕ → F) (G : Gp) (M : ℕ → Gp),
      l < n ^ m → M l = smul sk G →
      (∀ k, k < n ^ m → P k = kron k l * x ^ m + ∑ j ∈ Finset.range m, c k j * x ^ j) →
      let Y := fun j => (∑ k ∈ Finset.range (n ^ m), smul (c k j) (M k)) + smul (ρ j) G
      (∑ k ∈ Finset.range (n ^ m), smul (P k) (M k)) - (∑ j ∈ Finset.range m, smul (x ^ j) (Y j)) =
        smul (sk * x ^ m - ∑ j ∈ Finset.range m, ρ j * x ^ j) G := by
    intro n m l sk x P c ρ G M hl hMl hP Y
    have hPsum : (∑ k ∈ Finset.range (n ^ m), smul (P k) (M k)) =
        smul (sk * x ^ m) G +
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (n ^ m), smul (x ^ j * c k j) (M k) := by
      have hrew : (∑ k ∈ Finset.range (n ^ m), smul (P k) (M k)) =
          (∑ k ∈ Finset.range (n ^ m), smul (kron k l * x ^ m) (M k)) +
          (∑ k ∈ Finset.range (n ^ m), ∑ j ∈ Finset.range m, smul (x ^ j * c k j) (M k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hP k (Finset.mem_range.mp hk), haddL, ← hsumL]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
      rw [hrew, hsum_commG]
      congr 1
      have hsingle : (∑ k ∈ Finset.range (n ^ m), smul (kron k l * x ^ m) (M k)) =
          ∑ k ∈ Finset.range (n ^ m), if k = l then smul (x ^ m) (M k) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold kron
        by_cases hkl : k = l
        · simp [hkl]
        · simp [hkl, hzeroL]
      rw [hsingle]
      simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hl, ↓reduceIte, hMl, ← hmul, mul_comm (x ^ m) sk]
    have hYsum : (∑ j ∈ Finset.range m, smul (x ^ j) (Y j)) =
        (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (n ^ m), smul (x ^ j * c k j) (M k)) +
        smul (∑ j ∈ Finset.range m, ρ j * x ^ j) G := by
      dsimp only [Y]
      have hrew : (∑ j ∈ Finset.range m, smul (x ^ j) ((∑ k ∈ Finset.range (n ^ m), smul (c k j) (M k)) + smul (ρ j) G)) =
          (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (n ^ m), smul (x ^ j * c k j) (M k)) +
          (∑ j ∈ Finset.range m, smul (ρ j * x ^ j) G) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [haddR, hsumR, ← hmul, mul_comm (x ^ j) (ρ j)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hmul]
      rw [hrew, hsumL]
    rw [hPsum, hYsum, ← hsubL]
    abel
  exact ⟨hkron_rad, htrip_sum, hcollapse⟩

end B81G_1
