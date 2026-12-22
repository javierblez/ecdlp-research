import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B76G_1

open Finset

def vanish {F : Type*} [CommRing F] (N : ℕ) (ω : ℕ → F) (x : F) : F :=
  ∏ t ∈ Finset.range N, (x - ω t)

def lagNum {F : Type*} [CommRing F] (N i : ℕ) (ω : ℕ → F) (x : F) : F :=
  ∏ t ∈ Finset.range N, if t = i then (1 : F) else (x - ω t)

def lagBasis {F : Type*} [CommRing F] (N i : ℕ) (ω w : ℕ → F) (x : F) : F :=
  w i * lagNum N i ω x

def pedCom {F G : Type*} [AddCommGroup G] (smul : F → G → G) (m : ℕ) (H : ℕ → G) (v : ℕ → F) : G :=
  ∑ r ∈ Finset.range m, smul (v r) (H r)

def foldW {F : Type*} [CommRing F] (N : ℕ) (ω w : ℕ → F) (φ : ℕ → ℕ → F) (X : F) (r : ℕ) : F :=
  ∑ i ∈ Finset.range N, lagBasis N i ω w X * φ i r

def foldC {F G : Type*} [CommRing F] [AddCommGroup G] (smul : F → G → G)
    (N : ℕ) (ω w : ℕ → F) (C : ℕ → G) (X : F) : G :=
  ∑ i ∈ Finset.range N, smul (lagBasis N i ω w X) (C i)

def errPoly {F : Type*} [CommRing F] (n : ℕ) (β δ r : ℕ → F) (α : F) : F :=
  ∑ j ∈ Finset.range n, (β j + α * δ j) * r j

def protoTarget {F : Type*} [CommRing F] (N : ℕ) (ω w : ℕ → F) (Fα : F) (K : F → F) (X : F) : F :=
  Fα * lagBasis N 0 ω w X + vanish N ω X * K X

def polyEval {F : Type*} [CommRing F] (d : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range d, c i * x ^ i

def ruffiniCoeff {F : Type*} [CommRing F] (d : ℕ) (c : ℕ → F) (z : F) (j : ℕ) : F :=
  ∑ i ∈ Finset.range d, if j < i then c i * z ^ (i - 1 - j) else 0

private theorem sum_range_comm {A : Type*} [AddCommGroup A] (a b : ℕ) (g : ℕ → ℕ → A) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g i j) =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, g i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ]

private theorem smul_sum_range {F G : Type*} [CommRing F] [AddCommGroup G] (smul : F → G → G)
    (haddR : ∀ (a : F) (P Q : G), smul a (P + Q) = smul a P + smul a Q)
    (m : ℕ) (a : F) (f : ℕ → G) :
    smul a (∑ r ∈ Finset.range m, f r) = ∑ r ∈ Finset.range m, smul a (f r) := by
  have h0R : smul a 0 = 0 := by
    have h := haddR a 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  induction m with
  | zero => simp [h0R]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]

private theorem sum_smul_range {F G : Type*} [CommRing F] [AddCommGroup G] (smul : F → G → G)
    (h0 : ∀ P : G, smul 0 P = 0)
    (haddL : ∀ (a b : F) (P : G), smul (a + b) P = smul a P + smul b P)
    (m : ℕ) (f : ℕ → F) (P : G) :
    smul (∑ i ∈ Finset.range m, f i) P = ∑ i ∈ Finset.range m, smul (f i) P := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, haddL, ih]

private theorem lagBasis_delta {F : Type*} [CommRing F] (N : ℕ) (ω w : ℕ → F)
    (hw : ∀ i < N, w i * lagNum N i ω (ω i) = 1) (i j : ℕ) (hi : i < N) (hj : j < N) :
    lagBasis N i ω w (ω j) = if i = j then (1 : F) else 0 := by
  unfold lagBasis
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; exact hw i hi
  · simp only [hij, ite_false]
    have hzero : lagNum N i ω (ω j) = 0 := by
      unfold lagNum
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
      have hne : j ≠ i := Ne.symm hij
      simp [hne]
    rw [hzero, mul_zero]

private theorem geom_diff {F : Type*} [CommRing F] (i : ℕ) (x z : F) :
    (x - z) * ∑ j ∈ Finset.range i, x ^ j * z ^ (i - 1 - j) = x ^ i - z ^ i := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        (∑ j ∈ Finset.range n, x ^ j * z ^ (n + 1 - 1 - j)) =
          z * ∑ j ∈ Finset.range n, x ^ j * z ^ (n - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have hexp : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have h0 : n + 1 - 1 - n = 0 := by omega
    rw [hshift, h0, pow_zero, mul_one]
    calc (x - z) * (z * (∑ j ∈ Finset.range n, x ^ j * z ^ (n - 1 - j)) + x ^ n)
        = z * ((x - z) * ∑ j ∈ Finset.range n, x ^ j * z ^ (n - 1 - j)) + (x - z) * x ^ n := by ring
      _ = z * (x ^ n - z ^ n) + (x - z) * x ^ n := by rw [ih]
      _ = x ^ (n + 1) - z ^ (n + 1) := by ring

private theorem ruffini_factor {F : Type*} [CommRing F] (d : ℕ) (c : ℕ → F) (z x : F) :
    (x - z) * polyEval d (ruffiniCoeff d c z) x = polyEval d c x - polyEval d c z := by
  have hswap : polyEval d (ruffiniCoeff d c z) x =
      ∑ i ∈ Finset.range d, c i * ∑ j ∈ Finset.range i, x ^ j * z ^ (i - 1 - j) := by
    unfold polyEval ruffiniCoeff
    have h1 : (∑ j ∈ Finset.range d, (∑ i ∈ Finset.range d, if j < i then c i * z ^ (i - 1 - j) else 0) * x ^ j) =
        ∑ j ∈ Finset.range d, ∑ i ∈ Finset.range d, if j < i then c i * (x ^ j * z ^ (i - 1 - j)) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [h1, sum_range_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    rw [Finset.mul_sum]
    have hsplit : d = i + (d - i) := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    have htail : (∑ j ∈ Finset.range (d - i), if i + j < i then c i * (x ^ (i + j) * z ^ (i - 1 - (i + j))) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (i + j < i) := by omega
      simp [hnot]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j < i := Finset.mem_range.mp hj
    simp [hji]
  rw [hswap]
  unfold polyEval
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc (x - z) * (c i * ∑ j ∈ Finset.range i, x ^ j * z ^ (i - 1 - j))
      = c i * ((x - z) * ∑ j ∈ Finset.range i, x ^ j * z ^ (i - 1 - j)) := by ring
    _ = c i * (x ^ i - z ^ i) := by rw [geom_diff]
    _ = c i * x ^ i - c i * z ^ i := by ring

private theorem multi_root_quotient {F : Type*} [CommRing F] (d N : ℕ) (ω : ℕ → F) :
    ∀ (c : ℕ → F),
      (∀ i < N, polyEval d c (ω i) = 0) →
      (∀ i < N, ∀ j < N, i ≠ j → ∀ u : F, (ω i - ω j) * u = 0 → u = 0) →
      ∃ q : ℕ → F, ∀ x : F, polyEval d c x = vanish N ω x * polyEval d q x := by
  induction N with
  | zero =>
    intro c _ _
    exact ⟨c, fun x => by unfold vanish; simp⟩
  | succ N ih =>
    intro c hroots hreg
    obtain ⟨q1, hq1⟩ := ih c
      (fun i hi => hroots i (Nat.lt_succ_of_lt hi))
      (fun i hi j hj hij => hreg i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
    have hq1_zero : polyEval d q1 (ω N) = 0 := by
      have hprod0 : vanish N ω (ω N) * polyEval d q1 (ω N) = 0 := by
        rw [← hq1 (ω N), hroots N (Nat.lt_succ_self N)]
      have hcancel : ∀ k : ℕ, k ≤ N → ∀ u : F, vanish k ω (ω N) * u = 0 → u = 0 := by
        intro k
        induction k with
        | zero => intro _ u hu; unfold vanish at hu; simpa using hu
        | succ k ihk =>
          intro hk u hu
          unfold vanish at hu
          rw [Finset.prod_range_succ, mul_assoc] at hu
          have hstep : (ω N - ω k) * u = 0 := ihk (by omega) ((ω N - ω k) * u) hu
          exact hreg N (Nat.lt_succ_self N) k (by omega) (by omega) u hstep
      exact hcancel N (Nat.le_refl N) (polyEval d q1 (ω N)) hprod0
    refine ⟨ruffiniCoeff d q1 (ω N), fun x => ?_⟩
    have hfac := ruffini_factor d q1 (ω N) x
    rw [hq1_zero, sub_zero] at hfac
    rw [hq1 x]
    unfold vanish
    rw [Finset.prod_range_succ, ← hfac]
    ring

/-- `ProtoGalaxy` (Eagen-Gabizon, 2023) Arbitrary-`N` Multi-Instance Lagrange-Basis Folding,
    Perturbed Error Polynomial `F(α)` & Constructive Multi-Root Quotient `K(X)` Theorem. -/
theorem protogalaxy_multi_instance_folding
    {F G : Type*} [CommRing F] [AddCommGroup G] (smul : F → G → G)
    (h0 : ∀ P : G, smul 0 P = 0)
    (h1 : ∀ P : G, smul 1 P = P)
    (haddL : ∀ (a b : F) (P : G), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : G), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : G), smul (a * b) P = smul a (smul b P)) :
    (∀ (N m : ℕ) (ω w : ℕ → F) (φ : ℕ → ℕ → F) (H C : ℕ → G),
      (∀ i < N, w i * lagNum N i ω (ω i) = 1) →
      (∀ i < N, ∀ j < N, lagBasis N i ω w (ω j) = if i = j then (1 : F) else 0) ∧
      (∀ j < N, ∀ r : ℕ, foldW N ω w φ (ω j) r = φ j r) ∧
      (∀ j < N, foldC smul N ω w C (ω j) = C j) ∧
      ((∀ i < N, C i = pedCom smul m H (φ i)) →
        ∀ γ : F, pedCom smul m H (foldW N ω w φ γ) = foldC smul N ω w C γ)) ∧
    (∀ (n N : ℕ) (β δ r ω w : ℕ → F) (α Fα : F) (K : F → F),
      (errPoly n β δ r 0 = ∑ j ∈ Finset.range n, β j * r j) ∧
      (errPoly n β δ r α = (∑ j ∈ Finset.range n, β j * r j) + α * ∑ j ∈ Finset.range n, δ j * r j) ∧
      (0 < N → (∀ i < N, w i * lagNum N i ω (ω i) = 1) →
        protoTarget N ω w Fα K (ω 0) = Fα ∧
        ∀ j : ℕ, 0 < j → j < N → protoTarget N ω w Fα K (ω j) = 0)) ∧
    (∀ (d N : ℕ) (ω c : ℕ → F),
      (∀ i < N, polyEval d c (ω i) = 0) →
      (∀ i < N, ∀ j < N, i ≠ j → ∀ u : F, (ω i - ω j) * u = 0 → u = 0) →
      ∃ q : ℕ → F, ∀ x : F, polyEval d c x = vanish N ω x * polyEval d q x) := by
  have hlag : ∀ (N m : ℕ) (ω w : ℕ → F) (φ : ℕ → ℕ → F) (H C : ℕ → G),
      (∀ i < N, w i * lagNum N i ω (ω i) = 1) →
      (∀ i < N, ∀ j < N, lagBasis N i ω w (ω j) = if i = j then (1 : F) else 0) ∧
      (∀ j < N, ∀ r : ℕ, foldW N ω w φ (ω j) r = φ j r) ∧
      (∀ j < N, foldC smul N ω w C (ω j) = C j) ∧
      ((∀ i < N, C i = pedCom smul m H (φ i)) →
        ∀ γ : F, pedCom smul m H (foldW N ω w φ γ) = foldC smul N ω w C γ) := by
    intro N m ω w φ H C hw
    refine ⟨fun i hi j hj => lagBasis_delta N ω w hw i j hi hj, ?_, ?_, ?_⟩
    · intro j hj r
      unfold foldW
      have hite : (∑ i ∈ Finset.range N, lagBasis N i ω w (ω j) * φ i r) =
          ∑ i ∈ Finset.range N, if i = j then φ i r else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [lagBasis_delta N ω w hw i j (Finset.mem_range.mp hi) hj]
        split_ifs <;> ring
      rw [hite, Finset.sum_ite_eq' (Finset.range N) j (fun i => φ i r)]
      simp [Finset.mem_range.mpr hj]
    · intro j hj
      unfold foldC
      have hite : (∑ i ∈ Finset.range N, smul (lagBasis N i ω w (ω j)) (C i)) =
          ∑ i ∈ Finset.range N, if i = j then C i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [lagBasis_delta N ω w hw i j (Finset.mem_range.mp hi) hj]
        split_ifs
        · exact h1 (C i)
        · exact h0 (C i)
      rw [hite, Finset.sum_ite_eq' (Finset.range N) j C]
      simp [Finset.mem_range.mpr hj]
    · intro hC γ
      unfold pedCom foldW foldC
      have hL : (∑ r ∈ Finset.range m, smul (∑ i ∈ Finset.range N, lagBasis N i ω w γ * φ i r) (H r)) =
          ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range N, smul (lagBasis N i ω w γ) (smul (φ i r) (H r)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sum_smul_range smul h0 haddL]
        refine Finset.sum_congr rfl fun i _ => hmul _ _ _
      rw [hL, sum_range_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hC i (Finset.mem_range.mp hi)]
      unfold pedCom
      rw [smul_sum_range smul haddR]
  have herr : ∀ (n N : ℕ) (β δ r ω w : ℕ → F) (α Fα : F) (K : F → F),
      (errPoly n β δ r 0 = ∑ j ∈ Finset.range n, β j * r j) ∧
      (errPoly n β δ r α = (∑ j ∈ Finset.range n, β j * r j) + α * ∑ j ∈ Finset.range n, δ j * r j) ∧
      (0 < N → (∀ i < N, w i * lagNum N i ω (ω i) = 1) →
        protoTarget N ω w Fα K (ω 0) = Fα ∧
        ∀ j : ℕ, 0 < j → j < N → protoTarget N ω w Fα K (ω j) = 0) := by
    intro n N β δ r ω w α Fα K
    refine ⟨?_, ?_, ?_⟩
    · unfold errPoly; refine Finset.sum_congr rfl fun j _ => by ring
    · unfold errPoly
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro hN hw
      have hvan : ∀ j < N, vanish N ω (ω j) = 0 := fun j hj => by
        unfold vanish
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_self _)
      constructor
      · unfold protoTarget
        rw [lagBasis_delta N ω w hw 0 0 hN hN, hvan 0 hN]; simp
      · intro j hj0 hjN
        unfold protoTarget
        have hne : (0 : ℕ) ≠ j := by omega
        rw [lagBasis_delta N ω w hw 0 j hN hjN, if_neg hne, hvan j hjN]; ring
  exact ⟨hlag, herr, fun d N ω c => multi_root_quotient d N ω c⟩

end B76G_1
