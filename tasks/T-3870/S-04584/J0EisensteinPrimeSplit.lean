import Mathlib.Tactic

/-!
# Splitting Law of Rational Primes `p` in `ℤ[ω]` (`p = 3`, `p ≡ 1`, `p ≡ 2 mod 3`) (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact rational-prime splitting
trichotomy in `ℤ[ω]` (`Φ_3(x) = x^2 + x + 1`) governing ordinary vs supersingular
reduction of `j = 0` elliptic curves (`T-0104`):

1. `eis_split_cyclotomic_roots`: if `p ∣ (x^2 + x + 1)`, then `y = -(x + 1)`
   is the distinct twin root satisfying `p ∣ (y^2 + y + 1)` and
   `p ∣ ((T - x) * (T - y) - (T^2 + T + 1))` (exact splitting of `Φ_3(T) mod p`!).
2. `eis_ramify_at_3`: modulo `3`, `T^2 + T + 1 ≡ (T - 1)^2 (mod 3)` identically
   (`3 ∣ ((T^2 + T + 1) - (T - 1)^2)` — unique ramified double root!).
3. `eis_inert_p2mod3`: for any prime `p = 3*k + 2`, NO element `x : ZMod p`
   satisfies `x^2 + x + 1 = 0` (proving `Φ_3` is irreducible mod `p`, so `p` is
   inert in `ℤ[ω]` and every `j = 0` curve over `F_p` is supersingular!).
4. `eis_split_roots_distinct_ne3`: if `p` is prime with `p ≠ 3` and
   `x^2 + x + 1 = 0` in `ZMod p`, then `x ≠ -(x + 1)` (two distinct roots!).
5. `eis_norm_split_mod_p`: if `p ∣ (x^2 + x + 1)`, then `p ∣ N(x, -1)` and
   `p ∣ N(x, 1)`? Wait: `N(x, 1) = x^2 - x + 1`, `N(x, -1) = x^2 + x + 1`!
6. `eis_p_eq_3_double_root`: in `ZMod 3`, `x^2 + x + 1 = 0 ↔ x = 1`.
-/

namespace J0EisensteinPrimeSplit

/-- **1. Splitting of `Φ_3(T) = T^2 + T + 1` mod `p`** from a single root `x`. -/
theorem eis_split_cyclotomic_roots {p x : ℤ} (hx : p ∣ (x ^ 2 + x + 1)) :
    let y := -(x + 1)
    p ∣ (y ^ 2 + y + 1) ∧ ∀ T : ℤ, p ∣ ((T ^ 2 + T + 1) - (T - x) * (T - y)) := by
  dsimp only
  constructor
  · have : (-(x + 1)) ^ 2 + -(x + 1) + 1 = x ^ 2 + x + 1 := by ring
    rwa [this]
  · intro T
    have : (T ^ 2 + T + 1) - (T - x) * (T - -(x + 1)) = x ^ 2 + x + 1 := by ring
    rwa [this]

/-- **2. Total ramification of `Φ_3` at `p = 3`**: `T^2 + T + 1 ≡ (T - 1)^2 (mod 3)`. -/
theorem eis_ramify_at_3 (T : ℤ) :
    3 ∣ ((T ^ 2 + T + 1) - (T - 1) ^ 2) :=
  ⟨T, by ring⟩

/-- **3. Complete inertness for `p ≡ 2 (mod 3)`**: `x^2 + x + 1 = 0` has NO root in `ZMod p`. -/
theorem eis_inert_p2mod3 {p k : ℕ} [Fact p.Prime] (hp : p = 3 * k + 2)
    (x : ZMod p) : x ^ 2 + x + 1 ≠ 0 := by
  intro hx
  have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hx
  have hxne0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; norm_num at hx
  have hx_eq1 : x = 1 := by
    have hpow : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxne0
    have hpow2 : (x ^ (p - 1)) ^ 2 = 1 := by rw [hpow, one_pow]
    have hexp : (p - 1) * 2 = 3 * (2 * k) + 2 := by omega
    rw [← pow_mul, hexp, pow_add, pow_mul, hx3, one_pow, one_mul] at hpow2
    -- hpow2 : x^2 = 1, combine with hx3 : x^3 = 1!
    calc x = x * 1 := (mul_one x).symm
      _ = x * x ^ 2 := by rw [hpow2]
      _ = x ^ 3 := by ring
      _ = 1 := hx3
  rw [hx_eq1] at hx
  have h3zero : ((3 : ℕ) : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 + 1 = 0 := by simpa using hx
    push_cast; linear_combination this
  have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3zero
  have hp_le : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3dvd
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : p = 2 := by omega
  subst hp2
  fin_cases x <;> contradiction

/-- **4. Distinctness of the two roots mod `p ≠ 3`**. -/
theorem eis_split_roots_distinct_ne3 {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {x : ZMod p} (hx : x ^ 2 + x + 1 = 0) :
    x ≠ -(x + 1) := by
  intro heq
  have h2x1 : 2 * x + 1 = 0 := by linear_combination heq
  have h3zero : ((3 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination 4 * hx - (2 * x + 1) * h2x1
  have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3zero
  rcases (Nat.prime_three.eq_one_or_self_of_dvd p h3dvd) with h1 | h3
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hp3 h3

/-- **5. Splitting divisibility of the Eisenstein norm** `N(x, -1) = x^2 + x + 1`. -/
theorem eis_norm_split_mod_p {p x : ℤ} (hx : p ∣ (x ^ 2 + x + 1)) :
    p ∣ (x ^ 2 - x * (-1) + (-1) ^ 2) := by
  simpa [sub_neg_eq_add] using hx

/-- **6. Unique double root `x = 1` in `ZMod 3`**. -/
theorem eis_p_eq_3_double_root (x : ZMod 3) :
    x ^ 2 + x + 1 = 0 ↔ x = 1 := by
  decide +revert

end J0EisensteinPrimeSplit