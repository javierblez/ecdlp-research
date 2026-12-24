import Mathlib

/-!
# ECDLP.R901J0.H1: exact `u = x^3` compression of `j = 0` division polynomials

For `E_b : y^2 = x^3 + b` over any commutative ring `R` we work with the
normalized division polynomial `divPolyF b n` in `x` alone: for odd `n` it is
the classical division polynomial `psi_n` and for even `n` it is `psi_n/(2y)`.
The pure-`u` recurrence `divPolyG b n` records the same polynomials after
writing `u = x^3`.

The main theorem proves by strong induction that
`divPolyF b n = X^(delta3 n) * (divPolyG b n).comp (X^3)`, where
`delta3 n = 1` exactly when `3 | n` and `0` otherwise.  As a corollary we
obtain the strict `mu_3`-invariance / beta-equivariance.
-/

open Polynomial

namespace ECDLP.R901J0

variable {R : Type*} [CommRing R]

/-- The exponent of `x` left over when an `x`-only `j = 0` division polynomial
is compressed in `u = x^3`: `1` for multiples of `3`, `0` otherwise. -/
def delta3 (n : ℕ) : ℕ := if n % 3 = 0 then 1 else 0

/-- Normalized `x`-only division polynomials of `E_b : y^2 = x^3 + b`.
For odd `n` this is `psi_n`; for even `n` it is `psi_n / (2y)`.  The
recurrences are division-free and therefore valid over any commutative ring. -/
noncomputable def divPolyF (b : R) : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => C 3 * (X ^ 4 + C (4 * b) * X)
  | 4 => C 2 * (X ^ 6 + C (20 * b) * X ^ 3 + C (-8 * b ^ 2))
  | N + 5 =>
      let m := (N + 5) / 2
      if (N + 5) % 2 = 1 then
        if m % 2 = 0 then
          C 16 * (X ^ 3 + C b) ^ 2 * divPolyF b (m + 2) * (divPolyF b m) ^ 3 -
            divPolyF b (m - 1) * (divPolyF b (m + 1)) ^ 3
        else
          divPolyF b (m + 2) * (divPolyF b m) ^ 3 -
            C 16 * (X ^ 3 + C b) ^ 2 * divPolyF b (m - 1) * (divPolyF b (m + 1)) ^ 3
      else
        divPolyF b m * (divPolyF b (m + 2) * (divPolyF b (m - 1)) ^ 2 -
          divPolyF b (m - 2) * (divPolyF b (m + 1)) ^ 2)
termination_by n => n
decreasing_by all_goals omega

/-- Pure-`u` compressed `j = 0` division polynomial recurrence `G_n(u)` with
`u = x^3`. -/
noncomputable def divPolyG (b : R) : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => C 3 * (X + C (4 * b))
  | 4 => C 2 * (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2))
  | N + 5 =>
      let m := (N + 5) / 2
      if (N + 5) % 2 = 1 then
        if m % 2 = 0 then
          C 16 * (X + C b) ^ 2 * X ^ (delta3 m) * divPolyG b (m + 2) *
              (divPolyG b m) ^ 3 -
            X ^ (delta3 (m + 1)) * divPolyG b (m - 1) * (divPolyG b (m + 1)) ^ 3
        else
          X ^ (delta3 m) * divPolyG b (m + 2) * (divPolyG b m) ^ 3 -
            C 16 * (X + C b) ^ 2 * X ^ (delta3 (m + 1)) * divPolyG b (m - 1) *
              (divPolyG b (m + 1)) ^ 3
      else
        divPolyG b m * (X ^ (delta3 (m + 2)) * divPolyG b (m + 2) *
            (divPolyG b (m - 1)) ^ 2 -
          X ^ (delta3 (m + 1)) * divPolyG b (m - 2) * (divPolyG b (m + 1)) ^ 2)
termination_by n => n
decreasing_by all_goals omega

/-- Exact closed forms for `G_1` through `G_6`. -/
theorem divPolyG_closed_1 (b : R) : divPolyG b 1 = 1 := by
  simp [divPolyG]

theorem divPolyG_closed_2 (b : R) : divPolyG b 2 = 1 := by
  simp [divPolyG]

theorem divPolyG_closed_3 (b : R) :
    divPolyG b 3 = C 3 * (X + C (4 * b)) := by
  simp [divPolyG]

theorem divPolyG_closed_4 (b : R) :
    divPolyG b 4 = C 2 * (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2)) := by
  simp [divPolyG]

theorem divPolyG_closed_5 (b : R) :
    divPolyG b 5 =
      C 32 * (X + C b) ^ 2 * (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2)) -
        X * (C 3 * (X + C (4 * b))) ^ 3 := by
  simp [divPolyG, delta3]
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
  ring

theorem divPolyG_closed_6 (b : R) :
    divPolyG b 6 =
      C 3 * (X + C (4 * b)) *
        (C 32 * (X + C b) ^ 2 * (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2)) -
          X * (C 3 * (X + C (4 * b))) ^ 3 -
          (C 2 * (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2))) ^ 2) := by
  simp [divPolyG, delta3]
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
  ring

/-- Main H1 compression identity, valid for all `n` over any commutative ring
`R` and any parameter `b : R`. -/
theorem divPoly_compression (b : R) :
    ∀ n : ℕ, divPolyF b n = X ^ (delta3 n) * (divPolyG b n).comp (X ^ 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | N
    · simp [divPolyF, divPolyG, delta3]
    · simp [divPolyF, divPolyG, delta3]
    · simp [divPolyF, divPolyG, delta3]
    · simp [divPolyF, divPolyG, delta3]
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
      ring
    · simp [divPolyF, divPolyG, delta3]
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
      ring
    · simp only [divPolyF, divPolyG]
      set m := (N + 5) / 2 with hm_def
      have hmge : 2 ≤ m := by omega
      split_ifs with hN hm2
      · -- N+5 odd, m even
        have hNeq : N + 5 = 2 * m + 1 := by omega
        rw [ih (m + 2) (by omega), ih m (by omega), ih (m - 1) (by omega),
          ih (m + 1) (by omega)]
        have hlt3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h3 : m % 3 <;>
          (have h1 : (m + 1) % 3 = (m % 3 + 1) % 3 := by omega
           have h2 : (m + 2) % 3 = (m % 3 + 2) % 3 := by omega
           have hm1 : (m - 1) % 3 = (m % 3 + 2) % 3 := by omega
           have hN3 : (N + 5) % 3 = (2 * (m % 3) + 1) % 3 := by omega
           simp [delta3, h3, h1, h2, hm1, hN3]
           try simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
           ring)
      · -- N+5 odd, m odd
        have hNeq : N + 5 = 2 * m + 1 := by omega
        rw [ih (m + 2) (by omega), ih m (by omega), ih (m - 1) (by omega),
          ih (m + 1) (by omega)]
        have hlt3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h3 : m % 3 <;>
          (have h1 : (m + 1) % 3 = (m % 3 + 1) % 3 := by omega
           have h2 : (m + 2) % 3 = (m % 3 + 2) % 3 := by omega
           have hm1 : (m - 1) % 3 = (m % 3 + 2) % 3 := by omega
           have hN3 : (N + 5) % 3 = (2 * (m % 3) + 1) % 3 := by omega
           simp [delta3, h3, h1, h2, hm1, hN3]
           try simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
           ring)
      · -- N+5 even
        have hNeq : N + 5 = 2 * m := by omega
        rw [ih (m + 2) (by omega), ih m (by omega), ih (m - 1) (by omega),
          ih (m - 2) (by omega), ih (m + 1) (by omega)]
        have hlt3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h3 : m % 3 <;>
          (have h1 : (m + 1) % 3 = (m % 3 + 1) % 3 := by omega
           have h2 : (m + 2) % 3 = (m % 3 + 2) % 3 := by omega
           have hm1 : (m - 1) % 3 = (m % 3 + 2) % 3 := by omega
           have hm2' : (m - 2) % 3 = (m % 3 + 1) % 3 := by omega
           have hN3 : (N + 5) % 3 = (2 * (m % 3)) % 3 := by omega
           simp [delta3, h3, h1, h2, hm1, hm2', hN3]
           try simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
           ring)

/-- Strict `mu_3`-invariance for `3` not dividing `n` and beta-equivariance for
`3 | n`, obtained from the compression identity. -/
theorem divPoly_beta_equivariance (b β : R) (hβ : β ^ 3 = 1) (n : ℕ) :
    (divPolyF b n).comp (C β * X) =
      C (β ^ (delta3 n)) * divPolyF b n := by
  rw [divPoly_compression b n]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [Polynomial.comp_assoc (divPolyG b n) (X ^ 3) (C β * X)]
  have hX3 : (X ^ 3 : R[X]).comp (C β * X) = X ^ 3 := by
    simp only [Polynomial.pow_comp, Polynomial.X_comp]
    rw [mul_pow, ← map_pow, hβ]
    simp
  rw [hX3]
  have hd : delta3 n = 0 ∨ delta3 n = 1 := by
    unfold delta3
    split_ifs <;> simp
  rcases hd with hδ | hδ
  · simp [hδ]
  · simp [hδ, mul_pow, ← map_pow, hβ]
    ring

/-- Bundled statement `ECDLP.R901J0.H1`. -/
theorem H1 :
    (∀ (b : R) (n : ℕ),
        divPolyF b n = X ^ (delta3 n) * (divPolyG b n).comp (X ^ 3)) ∧
    (∀ (b β : R), β ^ 3 = 1 → ∀ n : ℕ,
        (divPolyF b n).comp (C β * X) =
          C (β ^ (delta3 n)) * divPolyF b n) := by
  exact ⟨divPoly_compression, divPoly_beta_equivariance⟩

end ECDLP.R901J0
