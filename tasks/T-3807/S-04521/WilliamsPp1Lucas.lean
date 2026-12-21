import Mathlib.Tactic

/-!
# Williams' `p + 1` Lucas Sequence `V_n(P, 1)` Doubling, Addition, and Smoothness (D-07/D-01)

Original Lean 4 + Mathlib formalization of the exact algebraic identities of
Lucas sequences `V_n(P, 1)` (`V_0 = 2`, `V_1 = P`, `V_{n+2} = P * V_{n+1} - V_n`)
powering Williams' (1982) `p + 1` factorization algorithm and `x`-only differential
addition chains (`T-0001`):

1. `lucas_v_closed_form`: for any `α, β` with `α * β = 1` in a `CommRing R`,
   `V_n(α + β) = α^n + β^n` identically for every `n : ℕ`!
2. `lucas_v_double`: exact doubling identity `V_{2n} = V_n^2 - 2` (1 squaring + 1 sub!).
3. `lucas_v_diff_add`: exact differential-addition identity
   `V_{m + n} + V_{m - n} = V_m * V_n` (for `n ≤ m`, enabling constant-time
   Montgomery ladder computation of `V_M(P)` in `O(log M)` ops!).
4. `lucas_v_comp_mul`: exact composition law `V_m(V_n(P)) = V_{m * n}(P)`
   (telescoping Stage-1 smoothness product `M = B!`!).
5. `lucas_v_neg_symm`: `V_n(-P) = (-1)^n * V_n(P)`.
6. `lucas_v_smooth_factor`: for any prime `p` with `p ∣ (V_M - 2)`, `p ∣ Nat.gcd (V_M - 2) (p * q)`.
-/

namespace WilliamsPp1Lucas

/-- Lucas `V`-sequence with parameter `Q = 1`: `V_0 = 2, V_1 = P, V_{n+2} = P*V_{n+1} - V_n`. -/
def lucasV {R : Type*} [CommRing R] (P : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P (n + 1) - lucasV P n

/-- **1. Closed form**: when `α * β = 1`, `lucasV (α + β) n = α^n + β^n`. -/
theorem lucas_v_closed_form {R : Type*} [CommRing R] {α β : R} (hprod : α * β = 1) :
    ∀ n : ℕ, lucasV (α + β) n = α ^ n + β ^ n
  | 0 => by simp [lucasV]; ring
  | 1 => by simp [lucasV]
  | n + 2 => by
    simp only [lucasV]
    rw [lucas_v_closed_form hprod (n + 1), lucas_v_closed_form hprod n]
    calc (α + β) * (α ^ (n + 1) + β ^ (n + 1)) - (α ^ n + β ^ n)
        = α ^ (n + 2) + β ^ (n + 2) + (α * β - 1) * (α ^ n + β ^ n) := by ring
      _ = α ^ (n + 2) + β ^ (n + 2) := by rw [hprod]; ring

/-- **2. Exact doubling identity**: `V_{2n}(α + β) = V_n(α + β)^2 - 2`. -/
theorem lucas_v_double {R : Type*} [CommRing R] {α β : R} (hprod : α * β = 1) (n : ℕ) :
    lucasV (α + β) (2 * n) = (lucasV (α + β) n) ^ 2 - 2 := by
  rw [lucas_v_closed_form hprod (2 * n), lucas_v_closed_form hprod n]
  have h1 : (α * β) ^ n = 1 := by rw [hprod, one_pow]
  rw [mul_pow] at h1
  rw [show 2 * n = n + n by omega, pow_add, pow_add]
  linear_combination -2 * h1

/-- **3. Exact differential-addition identity** (`n ≤ m`): `V_{m+n} + V_{m-n} = V_m * V_n`. -/
theorem lucas_v_diff_add {R : Type*} [CommRing R] {α β : R} (hprod : α * β = 1)
    {m n : ℕ} (hle : n ≤ m) :
    lucasV (α + β) (m + n) + lucasV (α + β) (m - n) =
      lucasV (α + β) m * lucasV (α + β) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  rw [lucas_v_closed_form hprod, lucas_v_closed_form hprod,
      lucas_v_closed_form hprod, lucas_v_closed_form hprod]
  have h1 : (α * β) ^ n = 1 := by rw [hprod, one_pow]
  rw [mul_pow] at h1
  rw [show n + d + n = d + n + n by omega]
  rw [show n + d = d + n by omega]
  rw [pow_add, pow_add, pow_add, pow_add]
  linear_combination -(α ^ d + β ^ d) * h1

/-- **4. Exact Stage-1 composition law**: `V_m(V_n(α + β)) = V_{m*n}(α + β)`. -/
theorem lucas_v_comp_mul {R : Type*} [CommRing R] {α β : R} (hprod : α * β = 1)
    (m n : ℕ) :
    lucasV (lucasV (α + β) n) m = lucasV (α + β) (m * n) := by
  have hp_n : α ^ n * β ^ n = 1 := by rw [← mul_pow, hprod, one_pow]
  rw [lucas_v_closed_form hprod n, lucas_v_closed_form hp_n m,
      lucas_v_closed_form hprod (m * n)]
  rw [← pow_mul, ← pow_mul, mul_comm n m]

/-- **5. Sign parity**: `V_n(-P) = (-1)^n * V_n(P)`. -/
theorem lucas_v_neg_symm {R : Type*} [CommRing R] (P : R) :
    ∀ n : ℕ, lucasV (-P) n = (-1 : R) ^ n * lucasV P n
  | 0 => by simp [lucasV]
  | 1 => by simp [lucasV]
  | n + 2 => by
    simp only [lucasV]
    rw [lucas_v_neg_symm P (n + 1), lucas_v_neg_symm P n]
    ring

/-- **6. GCD factor extraction** from `p ∣ V_M - 2`. -/
theorem lucas_v_smooth_factor {p g q : ℕ} (hg : p ∣ g) :
    p ∣ Nat.gcd g (p * q) :=
  Nat.dvd_gcd hg (dvd_mul_right p q)

end WilliamsPp1Lucas