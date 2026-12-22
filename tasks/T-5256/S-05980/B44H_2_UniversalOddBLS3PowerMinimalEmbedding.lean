import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace B44H_2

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

/-- Universal Odd 3-Power `BLS-(3^(b+1))` (`∀ b : ℕ` — `BLS3, BLS9, BLS27, BLS81, BLS243, ...`)
    Exact Minimal Embedding Degree `k = 3^(b+1)` Theorem over `ℤ`. -/
theorem universal_odd_bls_3power_minimal_embedding
    (b : ℕ) (u p : ℤ)
    (hp : 3 * (p - u) = (u - 1) ^ 2 * (u ^ (2 * 3 ^ b) + u ^ (3 ^ b) + 1)) :
    let m := 3 ^ b
    let k := 3 ^ (b + 1)
    let r := u ^ (2 * m) + u ^ m + 1
    (r ∣ (u ^ k - 1)) ∧
    (IsCoprime r 3 → r ∣ (p ^ k - 1)) ∧
    (IsCoprime r 3 → ¬(r ∣ 3) →
      ∀ d : ℕ, d ∣ k → d < k → ¬(r ∣ (u ^ d - 1)) ∧ ¬(r ∣ (p ^ d - 1))) := by
  dsimp only
  set m := 3 ^ b
  set k := 3 ^ (b + 1)
  set r := u ^ (2 * m) + u ^ m + 1
  have hk3 : k = 3 * m := by dsimp only [k, m]; rw [pow_succ, mul_comm]
  have hu2 : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have hu3 : u ^ k = (u ^ m) ^ 3 := by rw [hk3, mul_comm, pow_mul]
  have hr_eq : r = (u ^ m) ^ 2 + u ^ m + 1 := by dsimp only [r]; rw [hu2]
  have hfull_u : r ∣ (u ^ k - 1) := by
    refine ⟨u ^ m - 1, ?_⟩
    rw [hu3, hr_eq]; ring
  have hbez3 : r - (u ^ m + 2) * (u ^ m - 1) = 3 := by rw [hr_eq]; ring
  have hpu : IsCoprime r 3 → r ∣ (p - u) := fun hcop => by
    have h3pu : r ∣ 3 * (p - u) := ⟨(u - 1) ^ 2, by rw [hp, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_left h3pu
  have hfull_p : IsCoprime r 3 → r ∣ (p ^ k - 1) := fun hcop => by
    have hdiff : r ∣ (p ^ k - u ^ k) := dvd_trans (hpu hcop) (sub_dvd_pow_sub_pow_int p u k)
    have : p ^ k - 1 = (p ^ k - u ^ k) + (u ^ k - 1) := by ring
    rw [this]; exact dvd_add hdiff hfull_u
  refine ⟨hfull_u, hfull_p, ?_⟩
  intro hcop hnd3 d hdk hlt
  have hdm : d ∣ m := by
    rcases (Nat.dvd_prime_pow Nat.prime_three).mp hdk with ⟨j, hjb, rfl⟩
    have hjlt : j ≤ b := by
      by_contra hgt
      have hjeq : j = b + 1 := by omega
      subst hjeq; omega
    exact Nat.pow_dvd_pow 3 hjlt
  have hno_u : ¬(r ∣ (u ^ d - 1)) := by
    intro hrd
    have hm : r ∣ (u ^ m - 1) := dvd_trans hrd (int_pow_sub_one_dvd hdm)
    exact hnd3 (by rw [← hbez3]; exact dvd_sub (dvd_refl r) (dvd_mul_of_dvd_right hm _))
  refine ⟨hno_u, ?_⟩
  intro hrp
  have hdiff : r ∣ (p ^ d - u ^ d) := dvd_trans (hpu hcop) (sub_dvd_pow_sub_pow_int p u d)
  have : u ^ d - 1 = (p ^ d - 1) - (p ^ d - u ^ d) := by ring
  exact hno_u (by rw [this]; exact dvd_sub hrp hdiff)

end B44H_2
