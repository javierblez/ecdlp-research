import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B78G_1

open Finset

def powVec {F : Type*} [CommRing F] (x : F) (b : ℕ) : F :=
  x ^ (2 ^ b)

def monProd {F : Type*} [CommRing F] (m idx : ℕ) (z : ℕ → F) : F :=
  ∏ b ∈ Finset.range m, if (idx / 2 ^ b) % 2 = 0 then (1 : F) else z b

def powEval {F : Type*} [CommRing F] (N : ℕ) (f : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range N, f i * x ^ i

def whirWeight {F : Type*} [CommRing F] (m s : ℕ) (w0 : ℕ → F) (z : ℕ → ℕ → F) (γ : F) (i : ℕ) : F :=
  w0 i + ∑ t ∈ Finset.range s, γ ^ (t + 1) * monProd m i (z t)

def whirFoldF {F : Type*} [CommRing F] (α : F) (f : ℕ → F) (j : ℕ) : F :=
  f (2 * j) + α * f (2 * j + 1)

def whirMultiFold {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → F
  | 0, _, f => f 0
  | m + 1, α, f => whirMultiFold m (fun b => α (b + 1)) (whirFoldF (α 0) f)

private theorem sum_range_comm {F : Type*} [CommRing F] (a b : ℕ) (g : ℕ → ℕ → F) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g i j) =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, g i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ]

private theorem sum_range_even_odd {F : Type*} [CommRing F] (m : ℕ) (g : ℕ → F) :
    (∑ i ∈ Finset.range (2 * m), g i) =
      ∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private theorem monProd_powVec {F : Type*} [CommRing F] (m : ℕ) :
    ∀ (x : F) (i : ℕ), i < 2 ^ m → monProd m i (powVec x) = x ^ i := by
  induction m with
  | zero =>
    intro x i hi
    have hi0 : i = 0 := by omega
    subst hi0; unfold monProd; simp
  | succ m ih =>
    intro x i hi
    unfold monProd
    rw [Finset.prod_range_succ']
    have hq_lt : i / 2 < 2 ^ m := by
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hpref :
        (∏ b ∈ Finset.range m, if (i / 2 ^ (b + 1)) % 2 = 0 then (1 : F) else powVec x (b + 1)) =
          monProd m (i / 2) (powVec (x ^ 2)) := by
      unfold monProd
      refine Finset.prod_congr rfl fun b _ => ?_
      have hdiv : i / 2 ^ (b + 1) = (i / 2) / 2 ^ b := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hpow : powVec x (b + 1) = powVec (x ^ 2) b := by
        unfold powVec; rw [pow_succ', pow_mul]
      rw [hdiv, hpow]
    rw [hpref, ih (x ^ 2) (i / 2) hq_lt]
    have h0 : i / 2 ^ 0 = i := by simp
    rw [h0]
    by_cases hpar : i % 2 = 0
    · rw [if_pos hpar, mul_one, ← pow_mul]
      have hi_eq : 2 * (i / 2) = i := by omega
      rw [hi_eq]
    · rw [if_neg hpar]
      unfold powVec
      have hi_eq : 2 * (i / 2) + 1 = i := by omega
      rw [pow_zero, pow_one, ← pow_mul, ← pow_succ, hi_eq]

private theorem whirMultiFold_eq_mon {F : Type*} [CommRing F] (m : ℕ) :
    ∀ (α f : ℕ → F), whirMultiFold m α f = ∑ i ∈ Finset.range (2 ^ m), f i * monProd m i α := by
  induction m with
  | zero =>
    intro α f; unfold whirMultiFold monProd; simp
  | succ m ih =>
    intro α f
    change whirMultiFold m (fun b => α (b + 1)) (whirFoldF (α 0) f) =
      ∑ i ∈ Finset.range (2 ^ (m + 1)), f i * monProd (m + 1) i α
    rw [ih (fun b => α (b + 1)) (whirFoldF (α 0) f)]
    unfold whirFoldF
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow, sum_range_even_odd]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev : monProd (m + 1) (2 * j) α = monProd m j (fun b => α (b + 1)) := by
      unfold monProd; rw [Finset.prod_range_succ']
      have h0 : (2 * j / 2 ^ 0) % 2 = 0 := by omega
      rw [h0]; simp only [ite_true, mul_one]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hdiv : 2 * j / 2 ^ (b + 1) = j / 2 ^ b := by
        rw [pow_succ', Nat.mul_div_mul_left _ _ (by omega)]
      rw [hdiv]
    have hodd : monProd (m + 1) (2 * j + 1) α = monProd m j (fun b => α (b + 1)) * α 0 := by
      unfold monProd; rw [Finset.prod_range_succ']
      have h0 : (2 * j + 1) / 2 ^ 0 % 2 ≠ 0 := by omega
      rw [if_neg h0]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      have hdiv : (2 * j + 1) / 2 ^ (b + 1) = j / 2 ^ b := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h2j : (2 * j + 1) / 2 = j := by omega
        rw [h2j]
      rw [hdiv]
    rw [hev, hodd]; ring

/-- `WHIR` (Arnon-Chiesa-Fenzi-Yogev, 2024) Constrained Reed-Solomon Power-Vector Embedding,
    Multi-OOD Weight-Constraint Batching & `m`-Round Monomial Folding Theorem. -/
theorem whir_constrained_rs_batching {F : Type*} [CommRing F] :
    (∀ (m : ℕ) (f : ℕ → F) (x : F),
      (∀ i < 2 ^ m, monProd m i (powVec x) = x ^ i) ∧
      (∑ i ∈ Finset.range (2 ^ m), f i * monProd m i (powVec x)) = powEval (2 ^ m) f x) ∧
    (∀ (m s : ℕ) (f w0 : ℕ → F) (z : ℕ → ℕ → F) (x_ood : ℕ → F) (γ : F),
      (∑ i ∈ Finset.range (2 ^ m), f i * whirWeight m s w0 z γ i) =
        (∑ i ∈ Finset.range (2 ^ m), f i * w0 i) +
        ∑ t ∈ Finset.range s, γ ^ (t + 1) * ∑ i ∈ Finset.range (2 ^ m), f i * monProd m i (z t) ∧
      (∑ i ∈ Finset.range (2 ^ m), f i * whirWeight m s w0 (fun t => powVec (x_ood t)) γ i) =
        (∑ i ∈ Finset.range (2 ^ m), f i * w0 i) +
        ∑ t ∈ Finset.range s, γ ^ (t + 1) * powEval (2 ^ m) f (x_ood t)) ∧
    (∀ (m : ℕ) (α f : ℕ → F) (a x : F),
      whirMultiFold m α f = ∑ i ∈ Finset.range (2 ^ m), f i * monProd m i α ∧
      2 * x * powEval m (whirFoldF a f) (x ^ 2) =
        x * (powEval (2 * m) f x + powEval (2 * m) f (-x)) +
        a * (powEval (2 * m) f x - powEval (2 * m) f (-x))) := by
  have hemb : ∀ (m : ℕ) (f : ℕ → F) (x : F),
      (∀ i < 2 ^ m, monProd m i (powVec x) = x ^ i) ∧
      (∑ i ∈ Finset.range (2 ^ m), f i * monProd m i (powVec x)) = powEval (2 ^ m) f x := by
    intro m f x
    refine ⟨fun i hi => monProd_powVec m x i hi, ?_⟩
    unfold powEval
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [monProd_powVec m x i (Finset.mem_range.mp hi)]
  have hbatch : ∀ (m s : ℕ) (f w0 : ℕ → F) (z : ℕ → ℕ → F) (γ : F),
      (∑ i ∈ Finset.range (2 ^ m), f i * whirWeight m s w0 z γ i) =
        (∑ i ∈ Finset.range (2 ^ m), f i * w0 i) +
        ∑ t ∈ Finset.range s, γ ^ (t + 1) * ∑ i ∈ Finset.range (2 ^ m), f i * monProd m i (z t) := by
    intro m s f w0 z γ
    unfold whirWeight
    have hsplit : (∑ i ∈ Finset.range (2 ^ m), f i * (w0 i + ∑ t ∈ Finset.range s, γ ^ (t + 1) * monProd m i (z t))) =
        (∑ i ∈ Finset.range (2 ^ m), f i * w0 i) +
        ∑ i ∈ Finset.range (2 ^ m), ∑ t ∈ Finset.range s, γ ^ (t + 1) * (f i * monProd m i (z t)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, sum_range_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
  refine ⟨hemb, ?_, ?_⟩
  · intro m s f w0 z x_ood γ
    refine ⟨hbatch m s f w0 z γ, ?_⟩
    rw [hbatch m s f w0 (fun t => powVec (x_ood t)) γ]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [(hemb m f (x_ood t)).2]
  · intro m α f a x
    refine ⟨whirMultiFold_eq_mon m α f, ?_⟩
    unfold powEval whirFoldF
    rw [sum_range_even_odd m (fun i => f i * x ^ i), sum_range_even_odd m (fun i => f i * (-x) ^ i)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (-x) ^ (2 * j) = (x ^ 2) ^ j := by
      rw [pow_mul]; have hsq : (-x) ^ 2 = x ^ 2 := by ring
      rw [hsq]
    have hno : (-x) ^ (2 * j + 1) = -((x ^ 2) ^ j * x) := by rw [pow_succ, hne]; ring
    have hpe : x ^ (2 * j) = (x ^ 2) ^ j := by rw [pow_mul]
    have hpo : x ^ (2 * j + 1) = (x ^ 2) ^ j * x := by rw [pow_succ, hpe]
    rw [hne, hno, hpe, hpo]; ring

end B78G_1
