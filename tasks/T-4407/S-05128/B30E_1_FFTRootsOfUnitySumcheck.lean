import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B30E_1

open Finset

private lemma mul_fsum {R : Type*} [CommRing R] (a : R) (S : Finset ℕ) (f : ℕ → R) :
    a * ∑ i ∈ S, f i = ∑ i ∈ S, a * f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, mul_add, ih, sum_insert hx]

private lemma fsum_comm {R : Type*} [CommRing R] (S T : Finset ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ S, ∑ j ∈ T, f i j = ∑ j ∈ T, ∑ i ∈ S, f i j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp_rw [sum_insert hx, ih, sum_add_distrib]

private lemma geom_sum_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (q - 1) * ∑ i ∈ range n, q ^ i = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]; ring

/-- FFT Roots-of-Unity Vanishing Lemma & Univariate Sumcheck Constant-Term Extraction Theorem
    over ANY `Field F` (core algebraic identity of Plonk, Marlin, Aurora, FRI & Halo 2). -/
theorem fft_roots_of_unity_and_univariate_sumcheck {F : Type*} [Field F]
    (n : ℕ) (hn : 0 < n) (ω : F) (hωn : ω ^ n = 1)
    (hprim : ∀ j : ℕ, 0 < j → j < n → ω ^ j ≠ 1) (c : ℕ → F) :
    (∀ k : ℕ, ω ^ k ≠ 1 → ∑ i ∈ range n, (ω ^ k) ^ i = 0) ∧
    (∑ i ∈ range n, (ω ^ 0) ^ i = (n : F)) ∧
    (∑ i ∈ range n, (∑ j ∈ range n, c j * (ω ^ i) ^ j) = (n : F) * c 0) := by
  have hvan : ∀ k : ℕ, ω ^ k ≠ 1 → ∑ i ∈ range n, (ω ^ k) ^ i = 0 := by
    intro k hk
    have hsub_ne : ω ^ k - 1 ≠ 0 := sub_ne_zero.mpr hk
    have hmul : (ω ^ k - 1) * ∑ i ∈ range n, (ω ^ k) ^ i = 0 := by
      rw [geom_sum_mul]
      calc (ω ^ k) ^ n - 1 = (ω ^ n) ^ k - 1 := by rw [← pow_mul, mul_comm k n, pow_mul]
        _ = 1 ^ k - 1 := by rw [hωn]
        _ = 0 := by simp
    exact (mul_eq_zero.mp hmul).resolve_left hsub_ne
  have hk0 : ∑ i ∈ range n, (ω ^ 0) ^ i = (n : F) := by simp
  refine ⟨hvan, hk0, ?_⟩
  rw [fsum_comm]
  have hterm : ∀ j ∈ range n, ∑ i ∈ range n, c j * (ω ^ i) ^ j = if j = 0 then (n : F) * c 0 else 0 := by
    intro j hj
    rw [← mul_fsum]
    have hpow : ∀ i : ℕ, (ω ^ i) ^ j = (ω ^ j) ^ i := fun i => by rw [← pow_mul, mul_comm i j, pow_mul]
    simp_rw [hpow]
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte, pow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, mul_comm]
    · simp only [hj0, ↓reduceIte]
      have hjlt : j < n := mem_range.mp hj
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      rw [hvan j (hprim j hjpos hjlt), mul_zero]
  rw [sum_congr rfl hterm]
  have h0in : 0 ∈ range n := mem_range.mpr hn
  rw [Finset.sum_eq_single 0 (fun b _ hb => if_neg hb) (fun h => absurd h0in h)]
  simp

end B30E_1
