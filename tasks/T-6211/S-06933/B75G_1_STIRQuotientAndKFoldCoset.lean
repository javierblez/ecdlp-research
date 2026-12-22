import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B75G_1

open Finset

def polyEval {F : Type*} [CommRing F] (d : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range d, c i * x ^ i

def stirQuot {F : Type*} [CommRing F] (d : ℕ) (c : ℕ → F) (z x : F) : F :=
  ∑ i ∈ Finset.range d, c i * ∑ j ∈ Finset.range i, x ^ j * z ^ (i - 1 - j)

def vanish {F : Type*} [CommRing F] (s : ℕ) (r : ℕ → F) (x : F) : F :=
  ∏ j ∈ Finset.range s, (x - r j)

def vanishSkip {F : Type*} [CommRing F] (s t : ℕ) (r : ℕ → F) (x : F) : F :=
  ∏ j ∈ Finset.range s, if j = t then (1 : F) else (x - r j)

def kSplitEval {F : Type*} [CommRing F] (k : ℕ) (f_r : ℕ → F → F) (x : F) : F :=
  ∑ r ∈ Finset.range k, x ^ r * f_r r (x ^ k)

def kFoldEval {F : Type*} [CommRing F] (k : ℕ) (f_r : ℕ → F → F) (y α : F) : F :=
  ∑ r ∈ Finset.range k, α ^ r * f_r r y

private theorem sum_range_comm {F : Type*} [CommRing F] (a b : ℕ) (g : ℕ → ℕ → F) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g i j) =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, g i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ]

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

private theorem vanish_skip_mul {F : Type*} [CommRing F] (s t : ℕ) (ht : t < s) (r : ℕ → F) (x : F) :
    (x - r t) * vanishSkip s t r x = vanish s r x := by
  induction s with
  | zero => omega
  | succ m ih =>
    unfold vanishSkip vanish
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    by_cases htm : t = m
    · subst htm
      simp only [ite_true, mul_one]
      have heq : (∏ j ∈ Finset.range t, if j = t then (1 : F) else x - r j) =
          ∏ j ∈ Finset.range t, (x - r j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hlt : j < t := Finset.mem_range.mp hj
        simp [Nat.ne_of_lt hlt]
      rw [heq]; ring
    · have hlt : t < m := by omega
      have hne : m ≠ t := Ne.symm htm
      simp only [hne, ite_false]
      have hsub : (x - r t) * (∏ j ∈ Finset.range m, if j = t then (1 : F) else x - r j) =
          ∏ j ∈ Finset.range m, (x - r j) := ih hlt
      calc (x - r t) * ((∏ j ∈ Finset.range m, if j = t then (1 : F) else x - r j) * (x - r m))
          = ((x - r t) * ∏ j ∈ Finset.range m, if j = t then (1 : F) else x - r j) * (x - r m) := by ring
        _ = (∏ j ∈ Finset.range m, (x - r j)) * (x - r m) := by rw [hsub]

/-- `STIR` (Arnon-Chiesa-Fenzi-Yogev, CRYPTO 2024) Out-of-Domain Multi-Point Shifting Quotient &
    Arbitrary-`k`-Fold Coset Interpolation Theorem. -/
theorem stir_quotient_and_kfold_coset {F : Type*} [CommRing F] :
    (∀ (d : ℕ) (c : ℕ → F) (z x : F),
      (x - z) * stirQuot d c z x = polyEval d c x - polyEval d c z) ∧
    (∀ (d s : ℕ) (c r : ℕ → F) (β x : F),
      (∑ t ∈ Finset.range s, β ^ t * (polyEval d c x - polyEval d c (r t)) * vanishSkip s t r x) =
        vanish s r x * ∑ t ∈ Finset.range s, β ^ t * stirQuot d c (r t) x) ∧
    (∀ (k : ℕ) (ζ ζ_inv x x_inv α : F) (f_r : ℕ → F → F),
      ζ * ζ_inv = 1 → x * x_inv = 1 → ζ ^ k = 1 →
      (∀ r s : ℕ, r < k → s < k → r ≠ s → ∀ u : F, (ζ ^ r * ζ_inv ^ s - 1) * u = 0 → u = 0) →
      (∑ t ∈ Finset.range k,
          (∑ s ∈ Finset.range k, (α * x_inv * ζ_inv ^ t) ^ s) * kSplitEval k f_r (x * ζ ^ t)) =
        (k : F) * kFoldEval k f_r (x ^ k) α) := by
  have hquot : ∀ (d : ℕ) (c : ℕ → F) (z x : F),
      (x - z) * stirQuot d c z x = polyEval d c x - polyEval d c z := by
    intro d c z x
    unfold stirQuot polyEval
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (x - z) * (c i * ∑ j ∈ Finset.range i, x ^ j * z ^ (i - 1 - j))
        = c i * ((x - z) * ∑ j ∈ Finset.range i, x ^ j * z ^ (i - 1 - j)) := by ring
      _ = c i * (x ^ i - z ^ i) := by rw [geom_diff]
      _ = c i * x ^ i - c i * z ^ i := by ring
  have hbatch : ∀ (d s : ℕ) (c r : ℕ → F) (β x : F),
      (∑ t ∈ Finset.range s, β ^ t * (polyEval d c x - polyEval d c (r t)) * vanishSkip s t r x) =
        vanish s r x * ∑ t ∈ Finset.range s, β ^ t * stirQuot d c (r t) x := by
    intro d s c r β x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← hquot d c (r t) x, ← vanish_skip_mul s t (Finset.mem_range.mp ht) r x]
    ring
  have hfold : ∀ (k : ℕ) (ζ ζ_inv x x_inv α : F) (f_r : ℕ → F → F),
      ζ * ζ_inv = 1 → x * x_inv = 1 → ζ ^ k = 1 →
      (∀ r s : ℕ, r < k → s < k → r ≠ s → ∀ u : F, (ζ ^ r * ζ_inv ^ s - 1) * u = 0 → u = 0) →
      (∑ t ∈ Finset.range k,
          (∑ s ∈ Finset.range k, (α * x_inv * ζ_inv ^ t) ^ s) * kSplitEval k f_r (x * ζ ^ t)) =
        (k : F) * kFoldEval k f_r (x ^ k) α := by
    intro k ζ ζ_inv x x_inv α f_r hζinv hxinv hζk hprim
    have hζinvk : ζ_inv ^ k = 1 := by
      calc ζ_inv ^ k = 1 * ζ_inv ^ k := (one_mul _).symm
        _ = ζ ^ k * ζ_inv ^ k := by rw [hζk]
        _ = (ζ * ζ_inv) ^ k := (mul_pow ζ ζ_inv k).symm
        _ = 1 := by rw [hζinv, one_pow]
    have hstep1 :
        (∑ t ∈ Finset.range k,
            (∑ s ∈ Finset.range k, (α * x_inv * ζ_inv ^ t) ^ s) * kSplitEval k f_r (x * ζ ^ t)) =
          ∑ t ∈ Finset.range k, ∑ s ∈ Finset.range k, ∑ r ∈ Finset.range k,
            (α ^ s * x ^ r * x_inv ^ s * f_r r (x ^ k)) * (ζ ^ r * ζ_inv ^ s) ^ t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold kSplitEval
      have hxk : (x * ζ ^ t) ^ k = x ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm t k, pow_mul, hζk, one_pow, mul_one]
      rw [hxk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm t s, mul_comm r t, mul_comm s t]
      ring
    rw [hstep1, sum_range_comm]
    have hstep2 :
        (∑ s ∈ Finset.range k, ∑ t ∈ Finset.range k, ∑ r ∈ Finset.range k,
            (α ^ s * x ^ r * x_inv ^ s * f_r r (x ^ k)) * (ζ ^ r * ζ_inv ^ s) ^ t) =
          ∑ s ∈ Finset.range k, ∑ r ∈ Finset.range k,
            (α ^ s * x ^ r * x_inv ^ s * f_r r (x ^ k)) *
              ∑ t ∈ Finset.range k, (ζ ^ r * ζ_inv ^ s) ^ t := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sum_range_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
    rw [hstep2]
    unfold kFoldEval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s < k := Finset.mem_range.mp hs
    have hinner :
        (∑ r ∈ Finset.range k,
            (α ^ s * x ^ r * x_inv ^ s * f_r r (x ^ k)) *
              ∑ t ∈ Finset.range k, (ζ ^ r * ζ_inv ^ s) ^ t) =
          ∑ r ∈ Finset.range k, if r = s then (k : F) * (α ^ s * f_r s (x ^ k)) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      by_cases hrs : r = s
      · subst hrs
        simp only [ite_true]
        have hzz : ζ ^ r * ζ_inv ^ r = 1 := by rw [← mul_pow, hζinv, one_pow]
        have hxx : x ^ r * x_inv ^ r = 1 := by rw [← mul_pow, hxinv, one_pow]
        rw [hzz]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        calc α ^ r * x ^ r * x_inv ^ r * f_r r (x ^ k) * (k : F)
            = α ^ r * (x ^ r * x_inv ^ r) * f_r r (x ^ k) * (k : F) := by ring
          _ = (k : F) * (α ^ r * f_r r (x ^ k)) := by rw [hxx]; ring
      · simp only [hrs, ite_false]
        have hsum0 : (∑ t ∈ Finset.range k, (ζ ^ r * ζ_inv ^ s) ^ t) = 0 := by
          apply hprim r s hrk hsk hrs
          have hg := geom_diff k (ζ ^ r * ζ_inv ^ s) (1 : F)
          have hpow1 : (∑ j ∈ Finset.range k, (ζ ^ r * ζ_inv ^ s) ^ j * (1 : F) ^ (k - 1 - j)) =
              ∑ t ∈ Finset.range k, (ζ ^ r * ζ_inv ^ s) ^ t := by
            refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]
          rw [hpow1, mul_pow, ← pow_mul, mul_comm r k, pow_mul, hζk, one_pow,
              ← pow_mul, mul_comm s k, pow_mul, hζinvk, one_pow, one_mul, one_pow, sub_self] at hg
          exact hg
        rw [hsum0, mul_zero]
    rw [hinner, Finset.sum_ite_eq' (Finset.range k) s (fun _ => (k : F) * (α ^ s * f_r s (x ^ k)))]
    simp [hs]
  exact ⟨hquot, hbatch, hfold⟩

end B75G_1
