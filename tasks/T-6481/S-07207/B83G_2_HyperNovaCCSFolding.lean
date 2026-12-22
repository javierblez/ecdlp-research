import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B83G_2

def boolBit {F : Type*} [CommRing F] (idx b : ℕ) : F :=
  if (idx / 2 ^ b) % 2 = 1 then 1 else 0

def eqPoly {F : Type*} [CommRing F] (s : ℕ) (x y : ℕ → F) : F :=
  ∏ b ∈ Finset.range s, (x b * y b + (1 - x b) * (1 - y b))

def matVec {F : Type*} [CommRing F] (N : ℕ) (A : ℕ → ℕ → F) (z : ℕ → F) (x : ℕ) : F :=
  ∑ y ∈ Finset.range N, A x y * z y

def lcccsClaim {F : Type*} [CommRing F] (s N : ℕ) (A : ℕ → ℕ → F) (z r_x : ℕ → F) : F :=
  ∑ x ∈ Finset.range (2 ^ s), eqPoly s (boolBit x) r_x * matVec N A z x

def ccsPoly {F : Type*} [CommRing F] (N q : ℕ) (d : ℕ → ℕ) (c : ℕ → F)
    (S : ℕ → ℕ → ℕ) (M : ℕ → ℕ → ℕ → F) (z : ℕ → F) (x : ℕ) : F :=
  ∑ i ∈ Finset.range q, c i * ∏ k ∈ Finset.range (d i), matVec N (M (S i k)) z x

def pedCom {F Gp : Type*} [CommRing F] [AddCommGroup Gp] (smul : F → Gp → Gp)
    (N : ℕ) (G : ℕ → Gp) (H : Gp) (z : ℕ → F) (ρ : F) : Gp :=
  (∑ y ∈ Finset.range N, smul (z y) (G y)) + smul ρ H

/-- `HyperNova` (Kothapalli-Setty, CRYPTO 2023) CCS & Multi-Instance Linearized-CCS Folding Theorem:
    Arbitrary-`K` Matrix Linearity, `LCCCS` Evaluation/Commitment Homomorphism & Single-Sumcheck Collapse. -/
theorem hypernova_ccs_folding
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (N K : ℕ) (A : ℕ → ℕ → F) (z : ℕ → ℕ → F) (ρ : F) (x : ℕ),
      matVec N A (fun y => ∑ p ∈ Finset.range K, ρ ^ p * z p y) x =
        ∑ p ∈ Finset.range K, ρ ^ p * matVec N A (z p) x) ∧
    (∀ (s N K : ℕ) (A : ℕ → ℕ → F) (z : ℕ → ℕ → F) (r_x rr : ℕ → F) (ρ : F) (G : ℕ → Gp) (H : Gp),
      let z_fold := fun y => ∑ p ∈ Finset.range K, ρ ^ p * z p y
      let rr_fold := ∑ p ∈ Finset.range K, ρ ^ p * rr p
      lcccsClaim s N A z_fold r_x = (∑ p ∈ Finset.range K, ρ ^ p * lcccsClaim s N A (z p) r_x) ∧
      (∑ p ∈ Finset.range K, smul (ρ ^ p) (pedCom smul N G H (z p) (rr p))) =
        pedCom smul N G H z_fold rr_fold) ∧
    (∀ (s N L1 L2 t q : ℕ) (d : ℕ → ℕ) (c : ℕ → F) (S : ℕ → ℕ → ℕ)
      (M : ℕ → ℕ → ℕ → F) (zL zC : ℕ → ℕ → F) (r_x β : ℕ → F) (γ : F),
      (∀ l, l < L2 → ∀ x, x < 2 ^ s → ccsPoly N q d c S M (zC l) x = 0) →
      let g := fun x =>
        (∑ p ∈ Finset.range L1, ∑ j ∈ Finset.range t,
          γ ^ (p * t + j) * eqPoly s (boolBit x) r_x * matVec N (M j) (zL p) x) +
        (∑ l ∈ Finset.range L2,
          γ ^ (L1 * t + l) * eqPoly s (boolBit x) β * ccsPoly N q d c S M (zC l) x)
      (∑ x ∈ Finset.range (2 ^ s), g x) =
        ∑ p ∈ Finset.range L1, ∑ j ∈ Finset.range t,
          γ ^ (p * t + j) * lcccsClaim s N (M j) (zL p) r_x) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ c : F, smul c 0 = 0 := fun c => by
    have h := haddR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul c 0) (by rw [add_zero]; exact h.symm)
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
  have hsum_commF : ∀ (A B : ℕ) (f : ℕ → ℕ → F),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j := by
    intro A B f
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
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
  have hmat : ∀ (N K : ℕ) (A : ℕ → ℕ → F) (z : ℕ → ℕ → F) (ρ : F) (x : ℕ),
      matVec N A (fun y => ∑ p ∈ Finset.range K, ρ ^ p * z p y) x =
        ∑ p ∈ Finset.range K, ρ ^ p * matVec N A (z p) x := by
    intro N K A z ρ x
    unfold matVec
    have hlhs : (∑ y ∈ Finset.range N, A x y * ∑ p ∈ Finset.range K, ρ ^ p * z p y) =
        ∑ y ∈ Finset.range N, ∑ p ∈ Finset.range K, ρ ^ p * (A x y * z p y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hlhs, hsum_commF]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  have hlcccs : ∀ (s N K : ℕ) (A : ℕ → ℕ → F) (z : ℕ → ℕ → F) (r_x rr : ℕ → F) (ρ : F) (G : ℕ → Gp) (H : Gp),
      let z_fold := fun y => ∑ p ∈ Finset.range K, ρ ^ p * z p y
      let rr_fold := ∑ p ∈ Finset.range K, ρ ^ p * rr p
      lcccsClaim s N A z_fold r_x = (∑ p ∈ Finset.range K, ρ ^ p * lcccsClaim s N A (z p) r_x) ∧
      (∑ p ∈ Finset.range K, smul (ρ ^ p) (pedCom smul N G H (z p) (rr p))) =
        pedCom smul N G H z_fold rr_fold := by
    intro s N K A z r_x rr ρ G H z_fold rr_fold
    constructor
    · unfold lcccsClaim
      have hlhs : (∑ x ∈ Finset.range (2 ^ s), eqPoly s (boolBit x) r_x * matVec N A z_fold x) =
          ∑ x ∈ Finset.range (2 ^ s), ∑ p ∈ Finset.range K,
            ρ ^ p * (eqPoly s (boolBit x) r_x * matVec N A (z p) x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [z_fold]
        rw [hmat N K A z ρ x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hlhs, hsum_commF]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    · unfold pedCom
      have hrew : (∑ p ∈ Finset.range K, smul (ρ ^ p) ((∑ y ∈ Finset.range N, smul (z p y) (G y)) + smul (rr p) H)) =
          (∑ p ∈ Finset.range K, ∑ y ∈ Finset.range N, smul (ρ ^ p * z p y) (G y)) +
          (∑ p ∈ Finset.range K, smul (ρ ^ p * rr p) H) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [haddR, hsumR, ← hmul]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hmul]
      rw [hrew, hsum_commG, hsumL]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hsumL]
  have hsumcheck : ∀ (s N L1 L2 t q : ℕ) (d : ℕ → ℕ) (c : ℕ → F) (S : ℕ → ℕ → ℕ)
      (M : ℕ → ℕ → ℕ → F) (zL zC : ℕ → ℕ → F) (r_x β : ℕ → F) (γ : F),
      (∀ l, l < L2 → ∀ x, x < 2 ^ s → ccsPoly N q d c S M (zC l) x = 0) →
      let g := fun x =>
        (∑ p ∈ Finset.range L1, ∑ j ∈ Finset.range t,
          γ ^ (p * t + j) * eqPoly s (boolBit x) r_x * matVec N (M j) (zL p) x) +
        (∑ l ∈ Finset.range L2,
          γ ^ (L1 * t + l) * eqPoly s (boolBit x) β * ccsPoly N q d c S M (zC l) x)
      (∑ x ∈ Finset.range (2 ^ s), g x) =
        ∑ p ∈ Finset.range L1, ∑ j ∈ Finset.range t,
          γ ^ (p * t + j) * lcccsClaim s N (M j) (zL p) r_x := by
    intro s N L1 L2 t q d c S M zL zC r_x β γ hccs g
    dsimp only [g]
    have hdrop : (∑ x ∈ Finset.range (2 ^ s),
        ((∑ p ∈ Finset.range L1, ∑ j ∈ Finset.range t,
            γ ^ (p * t + j) * eqPoly s (boolBit x) r_x * matVec N (M j) (zL p) x) +
         (∑ l ∈ Finset.range L2,
            γ ^ (L1 * t + l) * eqPoly s (boolBit x) β * ccsPoly N q d c S M (zC l) x))) =
        ∑ x ∈ Finset.range (2 ^ s), ∑ p ∈ Finset.range L1, ∑ j ∈ Finset.range t,
          γ ^ (p * t + j) * (eqPoly s (boolBit x) r_x * matVec N (M j) (zL p) x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x < 2 ^ s := Finset.mem_range.mp hx
      have hzero_ccs : (∑ l ∈ Finset.range L2,
          γ ^ (L1 * t + l) * eqPoly s (boolBit x) β * ccsPoly N q d c S M (zC l) x) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [hccs l (Finset.mem_range.mp hl) x hx', mul_zero]
      rw [hzero_ccs, add_zero]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdrop, hsum_commF]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsum_commF]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold lcccsClaim
    rw [Finset.mul_sum]
  exact ⟨hmat, hlcccs, hsumcheck⟩

end B83G_2
