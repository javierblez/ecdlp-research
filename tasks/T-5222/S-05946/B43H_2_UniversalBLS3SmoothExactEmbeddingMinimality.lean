import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace B43H_2

private theorem sub_dvd_pow_sub_pow_int (a b : ℤ) (n : ℕ) : (a - b) ∣ (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ]; ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_left (a - b) (b ^ n))

private theorem int_pow_sub_one_dvd {x : ℤ} {d n : ℕ} (hd : d ∣ n) : (x ^ d - 1) ∣ (x ^ n - 1) := by
  rcases hd with ⟨q, rfl⟩
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow_int (x ^ d) 1 q

private theorem dvd_two_pow_mul_three_pow (a b d : ℕ) (hd : d ∣ 2 ^ a * 3 ^ b) :
    ∃ i j : ℕ, i ≤ a ∧ j ≤ b ∧ d = 2 ^ i * 3 ^ j := by
  induction a generalizing d with
  | zero =>
    simp only [pow_zero, one_mul] at hd
    rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd with ⟨j, hjb, rfl⟩
    exact ⟨0, j, le_refl 0, hjb, by simp⟩
  | succ a ih =>
    by_cases h2 : 2 ∣ d
    · rcases h2 with ⟨c, rfl⟩
      have hc : c ∣ 2 ^ a * 3 ^ b := by
        have : 2 * c ∣ 2 * (2 ^ a * 3 ^ b) := by
          rw [show 2 * (2 ^ a * 3 ^ b) = 2 ^ (a + 1) * 3 ^ b by rw [pow_succ]; ring]
          exact hd
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp this
      rcases ih c hc with ⟨i, j, hia, hjb, rfl⟩
      exact ⟨i + 1, j, by omega, hjb, by rw [pow_succ]; ring⟩
    · have hcop : Nat.Coprime d (2 ^ (a + 1)) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).pow_right (a + 1)
      have hd3 : d ∣ 3 ^ b := hcop.dvd_of_dvd_mul_left hd
      rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd3 with ⟨j, hjb, rfl⟩
      exact ⟨0, j, Nat.zero_le _, hjb, by simp⟩

private theorem proper_divisor_of_six_smooth (a b d : ℕ)
    (hd : d ∣ 6 * (2 ^ a * 3 ^ b)) (hlt : d < 6 * (2 ^ a * 3 ^ b)) :
    d ∣ 3 * (2 ^ a * 3 ^ b) ∨ d ∣ 2 * (2 ^ a * 3 ^ b) := by
  have hk : 6 * (2 ^ a * 3 ^ b) = 2 ^ (a + 1) * 3 ^ (b + 1) := by
    rw [pow_succ, pow_succ]; ring
  rw [hk] at hd hlt
  rcases dvd_two_pow_mul_three_pow (a + 1) (b + 1) d hd with ⟨i, j, hi, hj, rfl⟩
  have hnotboth : ¬(i = a + 1 ∧ j = b + 1) := by
    rintro ⟨rfl, rfl⟩; omega
  have hor : i ≤ a ∨ j ≤ b := by omega
  rcases hor with hia | hjb
  · left
    rw [show 3 * (2 ^ a * 3 ^ b) = 2 ^ a * 3 ^ (b + 1) by rw [pow_succ]; ring]
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 hia) (Nat.pow_dvd_pow 3 hj)
  · right
    rw [show 2 * (2 ^ a * 3 ^ b) = 2 ^ (a + 1) * 3 ^ b by rw [pow_succ]; ring]
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 hi) (Nat.pow_dvd_pow 3 hjb)

/-- Universal 3-Smooth `BLS-(6 * 2^a * 3^b)` (`∀ a b : ℕ` — `BLS6, BLS12, BLS18, BLS24, BLS36,
    BLS48, BLS54, BLS72, BLS96, ...`) Exact Minimal Embedding Degree `k = 6 * 2^a * 3^b` Theorem. -/
theorem universal_bls_3smooth_exact_embedding_minimality
    (a b : ℕ) (u p : ℤ)
    (hp : 3 * (p - u) = (u - 1) ^ 2 * (u ^ (2 * (2 ^ a * 3 ^ b)) - u ^ (2 ^ a * 3 ^ b) + 1)) :
    let m := 2 ^ a * 3 ^ b
    let k := 6 * m
    let r := u ^ (2 * m) - u ^ m + 1
    (r ∣ (u ^ k - 1)) ∧
    (IsCoprime r 3 → r ∣ (p ^ k - 1)) ∧
    (IsCoprime r 3 → ¬(r ∣ 2) → ¬(r ∣ 3) →
      ∀ d : ℕ, d ∣ k → d < k → ¬(r ∣ (u ^ d - 1)) ∧ ¬(r ∣ (p ^ d - 1))) := by
  dsimp only
  set m := 2 ^ a * 3 ^ b
  set k := 6 * m
  set r := u ^ (2 * m) - u ^ m + 1
  have hu2 : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have hu3 : u ^ (3 * m) = (u ^ m) ^ 3 := by rw [mul_comm, pow_mul]
  have hu6 : u ^ k = (u ^ m) ^ 6 := by dsimp only [k]; rw [mul_comm, pow_mul]
  have hr_eq : r = (u ^ m) ^ 2 - u ^ m + 1 := by dsimp only [r]; rw [hu2]
  have hfull_u : r ∣ (u ^ k - 1) := by
    refine ⟨(u ^ m + 1) * ((u ^ m) ^ 3 - 1), ?_⟩
    rw [hu6, hr_eq]; ring
  have hbez2 : (u ^ m + 1) * r - (u ^ (3 * m) - 1) = 2 := by rw [hu3, hr_eq]; ring
  have hbez3 : (u ^ m + 2) * r - (u ^ m + 1) * (u ^ (2 * m) - 1) = 3 := by rw [hu2, hr_eq]; ring
  have hpu : IsCoprime r 3 → r ∣ (p - u) := fun hcop => by
    have h3pu : r ∣ 3 * (p - u) := ⟨(u - 1) ^ 2, by rw [hp, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_left h3pu
  have hfull_p : IsCoprime r 3 → r ∣ (p ^ k - 1) := fun hcop => by
    have hdiff : r ∣ (p ^ k - u ^ k) := dvd_trans (hpu hcop) (sub_dvd_pow_sub_pow_int p u k)
    have : p ^ k - 1 = (p ^ k - u ^ k) + (u ^ k - 1) := by ring
    rw [this]; exact dvd_add hdiff hfull_u
  refine ⟨hfull_u, hfull_p, ?_⟩
  intro hcop hnd2 hnd3 d hdk hlt
  have hno_u : ¬(r ∣ (u ^ d - 1)) := by
    intro hrd
    rcases proper_divisor_of_six_smooth a b d hdk hlt with hd3 | hd2
    · have h3m : r ∣ (u ^ (3 * m) - 1) := dvd_trans hrd (int_pow_sub_one_dvd hd3)
      exact hnd2 (by rw [← hbez2]; exact dvd_sub (dvd_mul_left r _) h3m)
    · have h2m : r ∣ (u ^ (2 * m) - 1) := dvd_trans hrd (int_pow_sub_one_dvd hd2)
      exact hnd3 (by rw [← hbez3]; exact dvd_sub (dvd_mul_left r _) (dvd_mul_of_dvd_right h2m _))
  refine ⟨hno_u, ?_⟩
  intro hrp
  have hdiff : r ∣ (p ^ d - u ^ d) := dvd_trans (hpu hcop) (sub_dvd_pow_sub_pow_int p u d)
  have : u ^ d - 1 = (p ^ d - 1) - (p ^ d - u ^ d) := by ring
  exact hno_u (by rw [this]; exact dvd_sub hrp hdiff)

end B43H_2
