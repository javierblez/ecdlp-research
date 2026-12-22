import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B71G_2

open Finset

def univEmbed {F : Type*} [CommRing F] (n : ℕ) (f : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range (2 ^ n), f i * x ^ i

def fEven {F : Type*} (f : ℕ → F) (i : ℕ) : F := f (2 * i)
def fOdd {F : Type*} (f : ℕ → F) (i : ℕ) : F := f (2 * i + 1)

def fTensorFold {F : Type*} [CommRing F] (z : F) (f : ℕ → F) (i : ℕ) : F :=
  f (2 * i) + z * f (2 * i + 1)

def fLagFold {F : Type*} [CommRing F] (z : F) (f : ℕ → F) (i : ℕ) : F :=
  (1 - z) * f (2 * i) + z * f (2 * i + 1)

def geminiTensorRound {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → ℕ → F
  | 0, f, _ => f
  | k + 1, f, z => geminiTensorRound k (fTensorFold (z 0) f) (fun j => z (j + 1))

def geminiLagRound {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → ℕ → F
  | 0, f, _ => f
  | k + 1, f, z => geminiLagRound k (fLagFold (z 0) f) (fun j => z (j + 1))

def tensorEval {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → F
  | 0, f, _ => f 0
  | n + 1, f, z =>
      tensorEval n (fEven f) (fun j => z (j + 1)) +
        z 0 * tensorEval n (fOdd f) (fun j => z (j + 1))

def mleLowEval {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → F
  | 0, f, _ => f 0
  | n + 1, f, z =>
      (1 - z 0) * mleLowEval n (fEven f) (fun j => z (j + 1)) +
        z 0 * mleLowEval n (fOdd f) (fun j => z (j + 1))

private theorem sum_range_two_mul {F : Type*} [CommRing F] (m : ℕ) (f : ℕ → F) (x : F) :
    ∑ i ∈ Finset.range (2 * m), f i * x ^ i =
      (∑ i ∈ Finset.range m, f (2 * i) * (x ^ 2) ^ i) +
      x * ∑ i ∈ Finset.range m, f (2 * i + 1) * (x ^ 2) ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hp0 : (x ^ 2) ^ m = x ^ (2 * m) := by rw [← pow_mul]
    have hp1 : x * (x ^ 2) ^ m = x ^ (2 * m + 1) := by rw [hp0, pow_succ]; ring
    rw [hp0]
    calc (∑ i ∈ Finset.range m, f (2 * i) * (x ^ 2) ^ i) +
          x * (∑ i ∈ Finset.range m, f (2 * i + 1) * (x ^ 2) ^ i) +
          f (2 * m) * x ^ (2 * m) + f (2 * m + 1) * x ^ (2 * m + 1)
        = (∑ i ∈ Finset.range m, f (2 * i) * (x ^ 2) ^ i) + f (2 * m) * x ^ (2 * m) +
          (x * (∑ i ∈ Finset.range m, f (2 * i + 1) * (x ^ 2) ^ i) +
           f (2 * m + 1) * (x * x ^ (2 * m))) := by rw [pow_succ]; ring
      _ = _ := by ring

private theorem univ_even_odd {F : Type*} [CommRing F] (n : ℕ) (f : ℕ → F) (x : F) :
    univEmbed (n + 1) f x =
      univEmbed n (fEven f) (x ^ 2) + x * univEmbed n (fOdd f) (x ^ 2) := by
  unfold univEmbed fEven fOdd
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [h2, sum_range_two_mul]

private theorem tensorEval_linear {F : Type*} [CommRing F] (n : ℕ)
    (a b : F) (f g z : ℕ → F) :
    tensorEval n (fun i => a * f i + b * g i) z =
      a * tensorEval n f z + b * tensorEval n g z := by
  induction n generalizing f g z with
  | zero => simp [tensorEval]
  | succ n ih =>
    simp only [tensorEval]
    have hev : fEven (fun i => a * f i + b * g i) = fun i => a * fEven f i + b * fEven g i := rfl
    have hod : fOdd (fun i => a * f i + b * g i) = fun i => a * fOdd f i + b * fOdd g i := rfl
    rw [hev, hod, ih (fEven f) (fEven g) (fun j => z (j + 1)),
        ih (fOdd f) (fOdd g) (fun j => z (j + 1))]
    ring

private theorem mleLowEval_linear {F : Type*} [CommRing F] (n : ℕ)
    (a b : F) (f g z : ℕ → F) :
    mleLowEval n (fun i => a * f i + b * g i) z =
      a * mleLowEval n f z + b * mleLowEval n g z := by
  induction n generalizing f g z with
  | zero => simp [mleLowEval]
  | succ n ih =>
    simp only [mleLowEval]
    have hev : fEven (fun i => a * f i + b * g i) = fun i => a * fEven f i + b * fEven g i := rfl
    have hod : fOdd (fun i => a * f i + b * g i) = fun i => a * fOdd f i + b * fOdd g i := rfl
    rw [hev, hod, ih (fEven f) (fEven g) (fun j => z (j + 1)),
        ih (fOdd f) (fOdd g) (fun j => z (j + 1))]
    ring

/-- `Gemini` (Bootle-Chiesa-Sotiraki, EUROCRYPT 2022) Elastic Split-and-Fold Multilinear PCS:
    Even/Odd Decomposition, Division-Free Point Identities, Arbitrary-`n` Collapse & Batched KZG Check. -/
theorem gemini_elastic_split_fold_pcs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2)
    (h1_add : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_zero : ∀ P : G1, smul1 0 P = 0)
    (h2_sub : ∀ (a b : F) (Q : G2), smul2 (a - b) Q = smul2 a Q - smul2 b Q)
    (e : G1 → G2 → GT)
    (hbilin : ∀ (a b : F) (P : G1) (Q : G2), e (smul1 (a * b) P) Q = e (smul1 a P) (smul2 b Q)) :
    (∀ (n : ℕ) (f : ℕ → F) (x : F),
      univEmbed (n + 1) f x = univEmbed n (fEven f) (x ^ 2) + x * univEmbed n (fOdd f) (x ^ 2)) ∧
    (∀ (n : ℕ) (f : ℕ → F) (z β : F),
      2 * β * univEmbed n (fTensorFold z f) (β ^ 2) =
        (β + z) * univEmbed (n + 1) f β + (β - z) * univEmbed (n + 1) f (-β) ∧
      2 * β * univEmbed n (fLagFold z f) (β ^ 2) =
        (β * (1 - z) + z) * univEmbed (n + 1) f β + (β * (1 - z) - z) * univEmbed (n + 1) f (-β)) ∧
    (∀ (n : ℕ) (f z : ℕ → F) (x : F),
      univEmbed 0 (geminiTensorRound n f z) x = tensorEval n f z ∧
      univEmbed 0 (geminiLagRound n f z) x = mleLowEval n f z) ∧
    (∀ (n : ℕ) (p_tau v_val q_tau : ℕ → F) (γ τ pt : F) (P : G1) (Q : G2),
      (∀ j ∈ Finset.range n, p_tau j - v_val j = q_tau j * (τ - pt)) →
      e (smul1 (∑ j ∈ Finset.range n, γ ^ j * (p_tau j - v_val j)) P) Q =
        e (smul1 (∑ j ∈ Finset.range n, γ ^ j * q_tau j) P) (smul2 τ Q - smul2 pt Q)) := by
  have hpoint : ∀ (n : ℕ) (f : ℕ → F) (z β : F),
      2 * β * univEmbed n (fTensorFold z f) (β ^ 2) =
        (β + z) * univEmbed (n + 1) f β + (β - z) * univEmbed (n + 1) f (-β) ∧
      2 * β * univEmbed n (fLagFold z f) (β ^ 2) =
        (β * (1 - z) + z) * univEmbed (n + 1) f β + (β * (1 - z) - z) * univEmbed (n + 1) f (-β) := by
    intro n f z β
    have hpos := univ_even_odd n f β
    have hneg : univEmbed (n + 1) f (-β) =
        univEmbed n (fEven f) (β ^ 2) - β * univEmbed n (fOdd f) (β ^ 2) := by
      have h := univ_even_odd n f (-β)
      have hsq : (-β) ^ 2 = β ^ 2 := by ring
      rw [hsq] at h; rw [h]; ring
    have ht_fold : univEmbed n (fTensorFold z f) (β ^ 2) =
        univEmbed n (fEven f) (β ^ 2) + z * univEmbed n (fOdd f) (β ^ 2) := by
      unfold univEmbed fTensorFold fEven fOdd
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hl_fold : univEmbed n (fLagFold z f) (β ^ 2) =
        (1 - z) * univEmbed n (fEven f) (β ^ 2) + z * univEmbed n (fOdd f) (β ^ 2) := by
      unfold univEmbed fLagFold fEven fOdd
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    constructor
    · rw [ht_fold, hpos, hneg]; ring
    · rw [hl_fold, hpos, hneg]; ring
  have hcollapse_t : ∀ (n : ℕ) (f z : ℕ → F), geminiTensorRound n f z 0 = tensorEval n f z := by
    intro n
    induction n with
    | zero => intro f z; rfl
    | succ n ih =>
      intro f z
      simp only [geminiTensorRound, tensorEval]
      rw [ih (fTensorFold (z 0) f) (fun j => z (j + 1))]
      have hlin := tensorEval_linear n 1 (z 0) (fEven f) (fOdd f) (fun j => z (j + 1))
      have hfeq : fTensorFold (z 0) f = fun i => 1 * fEven f i + z 0 * fOdd f i := by
        funext i; unfold fTensorFold fEven fOdd; ring
      rw [hfeq, hlin, one_mul]
  have hcollapse_l : ∀ (n : ℕ) (f z : ℕ → F), geminiLagRound n f z 0 = mleLowEval n f z := by
    intro n
    induction n with
    | zero => intro f z; rfl
    | succ n ih =>
      intro f z
      simp only [geminiLagRound, mleLowEval]
      rw [ih (fLagFold (z 0) f) (fun j => z (j + 1))]
      have hlin := mleLowEval_linear n (1 - z 0) (z 0) (fEven f) (fOdd f) (fun j => z (j + 1))
      have hfeq : fLagFold (z 0) f = fun i => (1 - z 0) * fEven f i + z 0 * fOdd f i := rfl
      rw [hfeq, hlin]
  have hcollapse : ∀ (n : ℕ) (f z : ℕ → F) (x : F),
      univEmbed 0 (geminiTensorRound n f z) x = tensorEval n f z ∧
      univEmbed 0 (geminiLagRound n f z) x = mleLowEval n f z := by
    intro n f z x
    unfold univEmbed
    simp [hcollapse_t n f z, hcollapse_l n f z]
  have hpair : ∀ (n : ℕ) (p_tau v_val q_tau : ℕ → F) (γ τ pt : F) (P : G1) (Q : G2),
      (∀ j ∈ Finset.range n, p_tau j - v_val j = q_tau j * (τ - pt)) →
      e (smul1 (∑ j ∈ Finset.range n, γ ^ j * (p_tau j - v_val j)) P) Q =
        e (smul1 (∑ j ∈ Finset.range n, γ ^ j * q_tau j) P) (smul2 τ Q - smul2 pt Q) := by
    intro n p_tau v_val q_tau γ τ pt P Q hq
    have hsum : (∑ j ∈ Finset.range n, γ ^ j * (p_tau j - v_val j)) =
        (∑ j ∈ Finset.range n, γ ^ j * q_tau j) * (τ - pt) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hq j hj]; ring
    rw [hsum, hbilin _ (τ - pt) P Q, h2_sub]
  exact ⟨univ_even_odd, hpoint, hcollapse, hpair⟩

end B71G_2
