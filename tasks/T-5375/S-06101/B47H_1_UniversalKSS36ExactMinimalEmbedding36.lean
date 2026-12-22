import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B47H_1

def RKSS36 (x : ℤ) : ℤ := x ^ 12 + 683 * x ^ 6 + 117649

private theorem sub_dvd_pow_sub_pow_z (a b : ℤ) (n : ℕ) : (a - b) ∣ (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ]; ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_left (a - b) (b ^ n))

private theorem pow_sub_one_dvd {x : ℤ} {d n : ℕ} (hd : d ∣ n) : (x ^ d - 1) ∣ (x ^ n - 1) := by
  rcases hd with ⟨q, rfl⟩
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow_z (x ^ d) 1 q

private theorem isCoprime_sq_right {r c : ℤ} (h : IsCoprime r c) : IsCoprime r (c * c) :=
  h.mul_right h

/-- Universal `KSS36` (Kachisa-Schaefer-Scott 2008, `k = 36, j = 0`) Exact Modular Frobenius Tower &
    Exact Minimal Embedding Degree `k = 36` Theorem over `ℤ`. -/
theorem universal_kss36_exact_minimal_embedding_36
    (x p r : ℤ) (hr : r ∣ RKSS36 x)
    (hp : 28749 * p = x ^ 14 - 4 * x ^ 13 + 7 * x ^ 12 + 683 * x ^ 8 - 2510 * x ^ 7 +
                      4781 * x ^ 6 + 117649 * x ^ 2 - 386569 * x + 823543)
    (hcop3 : IsCoprime r 3) (hcop7 : IsCoprime r 7) (hcop37 : IsCoprime r 37) :
    (r ∣ (37 * p ^ 6 - (x ^ 6 + 360))) ∧
    (r ∣ (37 * p ^ 12 - (x ^ 6 + 323))) ∧
    (r ∣ (p ^ 18 + 1)) ∧
    (r ∣ (p ^ 36 - 1)) ∧
    (¬(r ∣ 2) → ¬(r ∣ 3) → ∀ d : ℕ, d ∣ 36 → d < 36 → ¬(r ∣ (p ^ d - 1))) := by
  have hcop111 : IsCoprime r 111 := by
    rw [show (111 : ℤ) = 3 * 37 by norm_num]; exact hcop3.mul_right hcop37
  have hcop37sq : IsCoprime r 1369 := by
    rw [show (1369 : ℤ) = 37 * 37 by norm_num]; exact isCoprime_sq_right hcop37
  have hcop7_2 : IsCoprime r 49 := by
    rw [show (49 : ℤ) = 7 * 7 by norm_num]; exact isCoprime_sq_right hcop7
  have hcop7_6 : IsCoprime r 117649 := by
    rw [show (117649 : ℤ) = 49 * (49 * 49) by norm_num]
    exact hcop7_2.mul_right (hcop7_2.mul_right hcop7_2)
  have hcop161 : IsCoprime r 161061481 := by
    rw [show (161061481 : ℤ) = 117649 * 1369 by norm_num]
    exact hcop7_6.mul_right hcop37sq
  have hstep1 : 111 * (259 * p - (2 * x ^ 7 + 757 * x)) = (x ^ 2 - 4 * x + 7) * RKSS36 x := by
    unfold RKSS36
    rw [show 111 * (259 * p - (2 * x ^ 7 + 757 * x)) = 28749 * p - 111 * (2 * x ^ 7 + 757 * x) by ring, hp]
    ring
  have hp1 : r ∣ (259 * p - (2 * x ^ 7 + 757 * x)) :=
    hcop111.dvd_of_dvd_mul_left (by rw [hstep1]; exact dvd_mul_of_dvd_right hr _)
  have hp2_37 : r ∣ 37 * (1813 * p ^ 2 - (8 * x ^ 8 + 2769 * x ^ 2)) := by
    have hsq : r ∣ ((259 * p) ^ 2 - (2 * x ^ 7 + 757 * x) ^ 2) :=
      dvd_trans hp1 (sub_dvd_pow_sub_pow_z (259 * p) (2 * x ^ 7 + 757 * x) 2)
    have hrem : (2 * x ^ 7 + 757 * x) ^ 2 - 37 * (8 * x ^ 8 + 2769 * x ^ 2) = 4 * x ^ 2 * RKSS36 x := by
      unfold RKSS36; ring
    have hsum : 37 * (1813 * p ^ 2 - (8 * x ^ 8 + 2769 * x ^ 2)) =
        ((259 * p) ^ 2 - (2 * x ^ 7 + 757 * x) ^ 2) +
        ((2 * x ^ 7 + 757 * x) ^ 2 - 37 * (8 * x ^ 8 + 2769 * x ^ 2)) := by ring
    rw [hsum, hrem]; exact dvd_add hsq (dvd_mul_of_dvd_right hr _)
  have hp2 : r ∣ (1813 * p ^ 2 - (8 * x ^ 8 + 2769 * x ^ 2)) := hcop37.dvd_of_dvd_mul_left hp2_37
  have hp6_161 : r ∣ 161061481 * (37 * p ^ 6 - (x ^ 6 + 360)) := by
    have hcb : r ∣ ((1813 * p ^ 2) ^ 3 - (8 * x ^ 8 + 2769 * x ^ 2) ^ 3) :=
      dvd_trans hp2 (sub_dvd_pow_sub_pow_z (1813 * p ^ 2) (8 * x ^ 8 + 2769 * x ^ 2) 3)
    have hrem : (8 * x ^ 8 + 2769 * x ^ 2) ^ 3 - 161061481 * (x ^ 6 + 360) =
        (512 * x ^ 12 + 181952 * x ^ 6 - 492840) * RKSS36 x := by
      unfold RKSS36; ring
    have hsum : 161061481 * (37 * p ^ 6 - (x ^ 6 + 360)) =
        ((1813 * p ^ 2) ^ 3 - (8 * x ^ 8 + 2769 * x ^ 2) ^ 3) +
        ((8 * x ^ 8 + 2769 * x ^ 2) ^ 3 - 161061481 * (x ^ 6 + 360)) := by ring
    rw [hsum, hrem]; exact dvd_add hcb (dvd_mul_of_dvd_right hr _)
  have hp6 : r ∣ (37 * p ^ 6 - (x ^ 6 + 360)) := hcop161.dvd_of_dvd_mul_left hp6_161
  have hp12_37 : r ∣ 37 * (37 * p ^ 12 - (x ^ 6 + 323)) := by
    have hsq : 37 * (37 * p ^ 12 - (x ^ 6 + 323)) =
        (37 * p ^ 6 + (x ^ 6 + 360)) * (37 * p ^ 6 - (x ^ 6 + 360)) + RKSS36 x := by
      unfold RKSS36; ring
    rw [hsq]; exact dvd_add (dvd_mul_of_dvd_right hp6 _) hr
  have hp12 : r ∣ (37 * p ^ 12 - (x ^ 6 + 323)) := hcop37.dvd_of_dvd_mul_left hp12_37
  have hp18_sq : r ∣ 1369 * (p ^ 18 + 1) := by
    have h18 : 1369 * (p ^ 18 + 1) =
        37 * p ^ 12 * (37 * p ^ 6 - (x ^ 6 + 360)) +
        (x ^ 6 + 360) * (37 * p ^ 12 - (x ^ 6 + 323)) + RKSS36 x := by
      unfold RKSS36; ring
    rw [h18]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hp6 _) (dvd_mul_of_dvd_right hp12 _)) hr
  have hp18 : r ∣ (p ^ 18 + 1) := hcop37sq.dvd_of_dvd_mul_left hp18_sq
  have hp36 : r ∣ (p ^ 36 - 1) := by
    have : p ^ 36 - 1 = (p ^ 18 - 1) * (p ^ 18 + 1) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hp18 _
  refine ⟨hp6, hp12, hp18, hp36, ?_⟩
  intro hnd2 hnd3 d hd36 hlt hpd
  have h12or18 : d ∣ 12 ∨ d ∣ 18 := by
    interval_cases d <;> first | exact absurd hd36 (by decide) | (left; decide) | (right; decide)
  rcases h12or18 with hd12 | hd18
  · have h12 : r ∣ (p ^ 12 - 1) := dvd_trans hpd (pow_sub_one_dvd hd12)
    have hx286 : r ∣ (x ^ 6 + 286) := by
      have : x ^ 6 + 286 = 37 * (p ^ 12 - 1) - (37 * p ^ 12 - (x ^ 6 + 323)) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h12 _) hp12
    have h3sq : r ∣ 1369 * 3 := by
      have : (1369 * 3 : ℤ) = RKSS36 x - (x ^ 6 + 397) * (x ^ 6 + 286) := by unfold RKSS36; ring
      rw [this]; exact dvd_sub hr (dvd_mul_of_dvd_right hx286 _)
    exact hnd3 (hcop37sq.dvd_of_dvd_mul_left h3sq)
  · have h18 : r ∣ (p ^ 18 - 1) := dvd_trans hpd (pow_sub_one_dvd hd18)
    have h2 : r ∣ 2 := by
      have : (2 : ℤ) = (p ^ 18 + 1) - (p ^ 18 - 1) := by ring
      rw [this]; exact dvd_sub hp18 h18
    exact hnd2 h2

end B47H_1
