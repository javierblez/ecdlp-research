import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace B44H_1

def RKSS18 (x : ℤ) : ℤ := x ^ 6 + 37 * x ^ 3 + 343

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

/-- Universal `KSS18` (Kachisa-Schaefer-Scott 2008, `k = 18, j = 0`) Exact Modular Frobenius Tower &
    Exact Minimal Embedding Degree `k = 18` Theorem over `ℤ`. -/
theorem universal_kss18_exact_minimal_embedding_18
    (x p r : ℤ) (hr : r ∣ RKSS18 x)
    (hp : 21 * p = x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4 +
                   259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401)
    (hcop3 : IsCoprime r 3) (hcop7 : IsCoprime r 7) :
    (r ∣ (p ^ 3 + x ^ 3 + 18)) ∧
    (r ∣ (p ^ 6 + x ^ 3 + 19)) ∧
    (r ∣ (p ^ 9 + 1)) ∧
    (r ∣ (p ^ 18 - 1)) ∧
    (¬(r ∣ 2) → ¬(r ∣ 3) → ∀ d : ℕ, d ∣ 18 → d < 18 → ¬(r ∣ (p ^ d - 1))) := by
  have h1id : 3 * (7 * p - (x ^ 4 + 16 * x)) = (x ^ 2 + 5 * x + 7) * RKSS18 x := by
    unfold RKSS18; rw [show 3 * (7 * p - (x ^ 4 + 16 * x)) = 21 * p - 3 * (x ^ 4 + 16 * x) by ring, hp]; ring
  have h7p : r ∣ (7 * p - (x ^ 4 + 16 * x)) := by
    have h3 : r ∣ 3 * (7 * p - (x ^ 4 + 16 * x)) := by rw [h1id]; exact dvd_mul_of_dvd_right hr _
    exact hcop3.dvd_of_dvd_mul_left h3
  have h343p3 : r ∣ 343 * (p ^ 3 + x ^ 3 + 18) := by
    have hcube : r ∣ ((7 * p) ^ 3 - (x ^ 4 + 16 * x) ^ 3) :=
      dvd_trans h7p (sub_dvd_pow_sub_pow_z (7 * p) (x ^ 4 + 16 * x) 3)
    have hrem : (x ^ 4 + 16 * x) ^ 3 + 343 * (x ^ 3 + 18) = (x ^ 6 + 11 * x ^ 3 + 18) * RKSS18 x := by
      unfold RKSS18; ring
    have hsum : 343 * (p ^ 3 + x ^ 3 + 18) =
        ((7 * p) ^ 3 - (x ^ 4 + 16 * x) ^ 3) + ((x ^ 4 + 16 * x) ^ 3 + 343 * (x ^ 3 + 18)) := by ring
    rw [hsum, hrem]
    exact dvd_add hcube (dvd_mul_of_dvd_right hr _)
  have hcop343 : IsCoprime r 343 := by
    rcases hcop7 with ⟨a, b, hab⟩
    refine ⟨a * (a ^ 2 * r ^ 2 + 21 * a * b * r + 147 * b ^ 2), b ^ 3, ?_⟩
    calc a * (a ^ 2 * r ^ 2 + 21 * a * b * r + 147 * b ^ 2) * r + b ^ 3 * 343
        = (a * r + b * 7) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hab]
      _ = 1 := by ring
  have hp3 : r ∣ (p ^ 3 + x ^ 3 + 18) := hcop343.dvd_of_dvd_mul_left h343p3
  have hp6 : r ∣ (p ^ 6 + x ^ 3 + 19) := by
    have hsq : p ^ 6 + x ^ 3 + 19 =
        (p ^ 3 - (x ^ 3 + 18)) * (p ^ 3 + x ^ 3 + 18) + RKSS18 x := by
      unfold RKSS18; ring
    rw [hsq]
    exact dvd_add (dvd_mul_of_dvd_right hp3 _) hr
  have hp9 : r ∣ (p ^ 9 + 1) := by
    have h9 : p ^ 9 + 1 =
        p ^ 6 * (p ^ 3 + x ^ 3 + 18) - (x ^ 3 + 18) * (p ^ 6 + x ^ 3 + 19) + RKSS18 x := by
      unfold RKSS18; ring
    rw [h9]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hp3 _) (dvd_mul_of_dvd_right hp6 _)) hr
  have hp18 : r ∣ (p ^ 18 - 1) := by
    have hfac : p ^ 18 - 1 = (p ^ 9 - 1) * (p ^ 9 + 1) := by ring
    rw [hfac]; exact dvd_mul_of_dvd_right hp9 _
  refine ⟨hp3, hp6, hp9, hp18, ?_⟩
  intro hnd2 hnd3 d hd18 hlt hpd
  have h6or9 : d ∣ 6 ∨ d ∣ 9 := by
    interval_cases d <;> first | exact absurd hd18 (by decide) | (left; decide) | (right; decide)
  rcases h6or9 with hd6 | hd9
  · have h6 : r ∣ (p ^ 6 - 1) := dvd_trans hpd (pow_sub_one_dvd hd6)
    have hx20 : r ∣ (x ^ 3 + 20) := by
      have : x ^ 3 + 20 = (p ^ 6 + x ^ 3 + 19) - (p ^ 6 - 1) := by ring
      rw [this]; exact dvd_sub hp6 h6
    have h3 : r ∣ 3 := by
      have : (3 : ℤ) = RKSS18 x - (x ^ 3 + 17) * (x ^ 3 + 20) := by unfold RKSS18; ring
      rw [this]; exact dvd_sub hr (dvd_mul_of_dvd_right hx20 _)
    exact hnd3 h3
  · have h9 : r ∣ (p ^ 9 - 1) := dvd_trans hpd (pow_sub_one_dvd hd9)
    have h2 : r ∣ 2 := by
      have : (2 : ℤ) = (p ^ 9 + 1) - (p ^ 9 - 1) := by ring
      rw [this]; exact dvd_sub hp9 h9
    exact hnd2 h2

end B44H_1
