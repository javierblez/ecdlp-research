import Mathlib.Tactic

namespace ECDLP.R360J0

/-- CRT divisibility step: if coprime moduli `m, n` both divide `d`, then
their product divides `d`. -/
theorem crt_unique_dvd (m n : ℕ) (hmn : Nat.Coprime m n) (x y : ℤ)
    (hm : (m : ℤ) ∣ x - y) (hn : (n : ℤ) ∣ x - y) :
    ((m : ℤ) * (n : ℤ)) ∣ x - y := by
  rcases hm with ⟨a, ha⟩
  have hn' : (n : ℤ) ∣ (m : ℤ) * a := by
    simpa [ha] using hn
  have hcop : Int.gcd (n : ℤ) (m : ℤ) = 1 := by
    exact_mod_cast hmn.symm
  have hna : (n : ℤ) ∣ a := Int.dvd_of_dvd_mul_right_of_gcd_one hn' hcop
  rcases hna with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  rw [ha, hb]
  ring

/-- If a positive integer `M` divides `d` and `|d| < M`, then `d = 0`. -/
theorem eq_of_abs_lt_of_dvd (M d : ℤ) (hM : 0 < M) (hdvd : M ∣ d)
    (hlt : |d| < M) : d = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : |q| < 1 := by
    have hMabs : |M| = M := abs_of_pos hM
    rw [abs_mul, hMabs] at hlt
    have hlt' : M * |q| < M * 1 := by simpa using hlt
    by_contra hge
    have hge1 : (1 : ℤ) ≤ |q| := by omega
    have hmono : M * 1 ≤ M * |q| :=
      mul_le_mul_of_nonneg_left hge1 (le_of_lt hM)
    omega
  have hq0 : q = 0 := by
    have hbounds := abs_lt.mp hq
    omega
  rw [hq0, mul_zero]

/-- Bounded CRT uniqueness: two integers congruent modulo coprime `m` and
`n` and differing by less than `m*n` in absolute value are equal. -/
theorem crt_bounded_eq (m n : ℕ) (hmn : Nat.Coprime m n) (x y : ℤ)
    (hm : (m : ℤ) ∣ x - y) (hn : (n : ℤ) ∣ x - y)
    (hM : 0 < (m : ℤ) * (n : ℤ))
    (hlt : |x - y| < (m : ℤ) * (n : ℤ)) : x = y := by
  have hdvd := crt_unique_dvd m n hmn x y hm hn
  have hzero := eq_of_abs_lt_of_dvd ((m : ℤ) * (n : ℤ)) (x - y) hM hdvd hlt
  linarith

/-- Kernel-checked concrete modulus comparison for T-7522: the product of
the 12 distinct smooth primes from the five twists exceeds the 47-bit curve
order `r = 140737505208193`. -/
theorem twist_crt_modulus_gt_r :
    (140737505208193 : ℕ) <
      2 * 3 * 7 * 13 * 19 * 79 * 103 * 331 * 421 * 433 * 7351 * 54517 := by
  norm_num

/-- Packaged CRT uniqueness and concrete twist-modulus certificate. -/
theorem main (m n : ℕ) (hmn : Nat.Coprime m n) (x y : ℤ)
    (hm : (m : ℤ) ∣ x - y) (hn : (n : ℤ) ∣ x - y)
    (hM : 0 < (m : ℤ) * (n : ℤ))
    (hlt : |x - y| < (m : ℤ) * (n : ℤ)) :
    x = y ∧ (140737505208193 : ℕ) <
      2 * 3 * 7 * 13 * 19 * 79 * 103 * 331 * 421 * 433 * 7351 * 54517 := by
  exact ⟨crt_bounded_eq m n hmn x y hm hn hM hlt, twist_crt_modulus_gt_r⟩

end ECDLP.R360J0
