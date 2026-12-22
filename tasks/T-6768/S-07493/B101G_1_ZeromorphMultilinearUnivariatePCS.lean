import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B101G_1

def Phi {F : Type*} [CommRing F] (m : ℕ) (Z : F) : F :=
  ∑ j ∈ Finset.range (2 ^ m), Z ^ j

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range (2 * m), f i) = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_mul {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range (A * B), f i) = ∑ t ∈ Finset.range B, ∑ r ∈ Finset.range A, f (r + A * t) := by
  induction B with
  | zero => simp
  | succ b ih =>
    have hm : A * (b + 1) = A * b + A := by ring
    rw [hm, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [add_comm]

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ k ∈ Finset.range B, f i k) =
    (∑ k ∈ Finset.range B, ∑ i ∈ Finset.range A, f i k) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Zeromorph` (Kohrita-Towa, CRYPTO 2023) Multilinear-to-Univariate PCS:
    `Phi_m` Geometric Splitting Laws & Arbitrary-`d` Quotient Lifting Theorem. -/
theorem zeromorph_multilinear_univariate_pcs
    {F : Type*} [CommRing F] :
    (∀ (m : ℕ) (Z : F),
      (Z - 1) * Phi m Z = Z ^ (2 ^ m) - 1 ∧
      Phi (m + 1) Z = (1 + Z ^ (2 ^ m)) * Phi m Z ∧
      Phi (m + 1) Z = (1 + Z) * Phi m (Z ^ 2)) ∧
    (∀ (d : ℕ) (u : ℕ → F) (v : F) (f : ℕ → F) (q : ℕ → ℕ → F) (Y : F),
      (∀ i < 2 ^ d, f i - v =
        ∑ k ∈ Finset.range d, ((if (i / 2 ^ k) % 2 = 1 then (1 : F) else 0) - u k) * q k (i % 2 ^ k)) →
      (∑ i ∈ Finset.range (2 ^ d), f i * Y ^ i) - v * Phi d Y =
        ∑ k ∈ Finset.range d,
          (Y ^ (2 ^ k) * Phi (d - 1 - k) (Y ^ (2 ^ (k + 1))) - u k * Phi (d - k) (Y ^ (2 ^ k))) *
          (∑ r ∈ Finset.range (2 ^ k), q k r * Y ^ r)) := by
  constructor
  · intro m Z
    have hdbl : Phi (m + 1) Z = (1 + Z ^ (2 ^ m)) * Phi m Z := by
      dsimp only [Phi]
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      rw [h2, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
    have hgeom : (Z - 1) * Phi m Z = Z ^ (2 ^ m) - 1 := by
      clear hdbl
      induction m with
      | zero => simp [Phi]
      | succ k ih =>
        have hdk : Phi (k + 1) Z = (1 + Z ^ (2 ^ k)) * Phi k Z := by
          dsimp only [Phi]
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          rw [h2, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
        have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        calc (Z - 1) * Phi (k + 1) Z
            = (1 + Z ^ (2 ^ k)) * ((Z - 1) * Phi k Z) := by rw [hdk]; ring
          _ = (1 + Z ^ (2 ^ k)) * (Z ^ (2 ^ k) - 1) := by rw [ih]
          _ = Z ^ (2 ^ k) * Z ^ (2 ^ k) - 1 := by ring
          _ = Z ^ (2 ^ (k + 1)) - 1 := by rw [hp, pow_add]
    have heo : Phi (m + 1) Z = (1 + Z) * Phi m (Z ^ 2) := by
      dsimp only [Phi]
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [h2, sum_range_two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, pow_mul]; ring
    exact ⟨hgeom, hdbl, heo⟩
  · intro d u v f q Y hquot
    have hLHS : (∑ i ∈ Finset.range (2 ^ d), f i * Y ^ i) - v * Phi d Y =
        ∑ i ∈ Finset.range (2 ^ d), (f i - v) * Y ^ i := by
      dsimp only [Phi]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hLHS]
    have hsub : (∑ i ∈ Finset.range (2 ^ d), (f i - v) * Y ^ i) =
        ∑ k ∈ Finset.range d, ∑ i ∈ Finset.range (2 ^ d),
          (((if (i / 2 ^ k) % 2 = 1 then (1 : F) else 0) - u k) * q k (i % 2 ^ k)) * Y ^ i := by
      rw [← sum_range_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hquot i (Finset.mem_range.mp hi), Finset.sum_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < d := Finset.mem_range.mp hk
    have hpow_split : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk_lt)]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
    rw [hpow_split, sum_range_mul]
    have hinner : (∑ s ∈ Finset.range (2 ^ (d - k)), ∑ r ∈ Finset.range (2 ^ k),
        (((if ((r + 2 ^ k * s) / 2 ^ k) % 2 = 1 then (1 : F) else 0) - u k) *
          q k ((r + 2 ^ k * s) % 2 ^ k)) * Y ^ (r + 2 ^ k * s)) =
        (∑ s ∈ Finset.range (2 ^ (d - k)),
          ((if s % 2 = 1 then (1 : F) else 0) - u k) * (Y ^ (2 ^ k)) ^ s) *
        (∑ r ∈ Finset.range (2 ^ k), q k r * Y ^ r) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt : r < 2 ^ k := Finset.mem_range.mp hr
      have hdiv : (r + 2 ^ k * s) / 2 ^ k = s := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr_lt, zero_add]
      have hmod : (r + 2 ^ k * s) % 2 ^ k = r := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      rw [hdiv, hmod, pow_add, pow_mul]; ring
    rw [hinner]
    congr 1
    have hsub_s : (∑ s ∈ Finset.range (2 ^ (d - k)),
        ((if s % 2 = 1 then (1 : F) else 0) - u k) * (Y ^ (2 ^ k)) ^ s) =
        (∑ s ∈ Finset.range (2 ^ (d - k)), (if s % 2 = 1 then (1 : F) else 0) * (Y ^ (2 ^ k)) ^ s) -
        u k * Phi (d - k) (Y ^ (2 ^ k)) := by
      dsimp only [Phi]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsub_s]
    congr 1
    have hdk : d - k = (d - 1 - k) + 1 := by omega
    have h2dk : 2 ^ (d - k) = 2 * 2 ^ (d - 1 - k) := by
      rw [hdk, pow_succ, mul_comm]
    rw [h2dk, sum_range_two_mul]
    dsimp only [Phi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hm0 : (2 * t) % 2 ≠ 1 := by omega
    have hm1 : (2 * t + 1) % 2 = 1 := by omega
    rw [if_neg hm0, if_pos hm1, zero_mul, zero_add, one_mul]
    have hstep : (Y ^ 2 ^ k) ^ (2 * t + 1) = Y ^ 2 ^ k * (Y ^ 2 ^ (k + 1)) ^ t := by
      rw [pow_succ, mul_comm, ← pow_mul, ← pow_mul]
      congr 1; congr 1; ring
    exact hstep

end B101G_1
