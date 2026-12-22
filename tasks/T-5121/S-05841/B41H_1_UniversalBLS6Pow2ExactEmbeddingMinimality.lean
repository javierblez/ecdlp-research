import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace B41H_1

private theorem sub_dvd_pow_sub_pow_int (a b : ℤ) (n : ℕ) :
    (a - b) ∣ (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ]; ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_left (a - b) (b ^ n))

private theorem int_pow_sub_one_dvd {x : ℤ} {d n : ℕ} (hd : d ∣ n) :
    (x ^ d - 1) ∣ (x ^ n - 1) := by
  rcases hd with ⟨q, rfl⟩
  rw [pow_mul]
  simpa using sub_dvd_pow_sub_pow_int (x ^ d) 1 q

private theorem dvd_sub_pow {r a b : ℤ} (h : r ∣ (a - b)) (d : ℕ) :
    r ∣ (a ^ d - b ^ d) :=
  dvd_trans h (sub_dvd_pow_sub_pow_int a b d)

private theorem proper_divisor_of_six_pow2 (a d : ℕ) (hd : d ∣ 6 * 2 ^ a) (hlt : d < 6 * 2 ^ a) :
    d ∣ 3 * 2 ^ a ∨ d ∣ 2 * 2 ^ a := by
  have h6 : 6 * 2 ^ a = 3 * (2 * 2 ^ a) := by ring
  by_cases h3 : 3 ∣ d
  · left
    rcases h3 with ⟨c, rfl⟩
    have hc_dvd : c ∣ 2 * 2 ^ a := by
      rw [h6] at hd
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3)).mp hd
    have hc_lt : c < 2 ^ (a + 1) := by
      have : 3 * c < 3 * 2 ^ (a + 1) := by
        calc 3 * c < 6 * 2 ^ a := hlt
          _ = 3 * 2 ^ (a + 1) := by rw [pow_succ]; ring
      omega
    have hc_pow : c ∣ 2 ^ (a + 1) := by
      simpa [pow_succ, mul_comm] using hc_dvd
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hc_pow with ⟨j, hjle, rfl⟩
    have hj_lt : j < a + 1 := by
      by_contra hge
      have hge' : a + 1 ≤ j := by omega
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge'
      omega
    have hj_le : j ≤ a := by omega
    have h2j : 2 ^ j ∣ 2 ^ a := Nat.pow_dvd_pow 2 hj_le
    exact Nat.mul_dvd_mul_left 3 h2j
  · right
    have hcop : Nat.Coprime d 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    rw [h6] at hd
    exact hcop.dvd_of_dvd_mul_left hd

/-- Universal `BLS-(6 * 2^a)` (`∀ a : ℕ`: `BLS6, BLS12, BLS24, BLS48, BLS96, ...`) Exact Minimal
    Embedding Degree `k = 6 * 2^a` Theorem over `ℤ`. -/
theorem universal_bls6pow2_exact_embedding_minimality
    (a : ℕ) (u p : ℤ)
    (hp : 3 * (p - u) = (u - 1) ^ 2 * (u ^ (2 * 2 ^ a) - u ^ (2 ^ a) + 1)) :
    let m := 2 ^ a
    let k := 6 * m
    let r := u ^ (2 * m) - u ^ m + 1
    (r ∣ (u ^ k - 1)) ∧
    ((u ^ m + 1) * r - (u ^ (3 * m) - 1) = 2) ∧
    ((u ^ m + 2) * r - (u ^ m + 1) * (u ^ (2 * m) - 1) = 3) ∧
    (IsCoprime r 3 → r ∣ (p ^ k - 1)) ∧
    (IsCoprime r 3 → ¬(r ∣ 2) → ¬(r ∣ 3) →
      ∀ d : ℕ, d ∣ k → d < k → ¬(r ∣ (u ^ d - 1)) ∧ ¬(r ∣ (p ^ d - 1))) := by
  dsimp only
  set m := 2 ^ a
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
    have hdiff : r ∣ (p ^ k - u ^ k) := dvd_sub_pow (hpu hcop) k
    have : p ^ k - 1 = (p ^ k - u ^ k) + (u ^ k - 1) := by ring
    rw [this]; exact dvd_add hdiff hfull_u
  refine ⟨hfull_u, hbez2, hbez3, hfull_p, ?_⟩
  intro hcop hnd2 hnd3 d hdk hlt
  have hno_u : ¬(r ∣ (u ^ d - 1)) := by
    intro hrd
    rcases proper_divisor_of_six_pow2 a d hdk hlt with hd3 | hd2
    · have h3m : r ∣ (u ^ (3 * m) - 1) := dvd_trans hrd (int_pow_sub_one_dvd hd3)
      have h2 : r ∣ 2 := by
        rw [← hbez2]; exact dvd_sub (dvd_mul_left r _) h3m
      exact hnd2 h2
    · have h2m : r ∣ (u ^ (2 * m) - 1) := dvd_trans hrd (int_pow_sub_one_dvd hd2)
      have h3 : r ∣ 3 := by
        rw [← hbez3]; exact dvd_sub (dvd_mul_left r _) (dvd_mul_of_dvd_right h2m _)
      exact hnd3 h3
  refine ⟨hno_u, ?_⟩
  intro hrp
  have hdiff : r ∣ (p ^ d - u ^ d) := dvd_sub_pow (hpu hcop) d
  have : u ^ d - 1 = (p ^ d - 1) - (p ^ d - u ^ d) := by ring
  exact hno_u (by rw [this]; exact dvd_sub hrp hdiff)

end B41H_1
