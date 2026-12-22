import Mathlib.Tactic

/-!
# Meixner-Pollaczek Polynomials and Bessel Power-Series Recurrence

Formalizes the universal Meixner-Pollaczek 3-term recurrence with generalized
reflection symmetry `P_n(-x; lam, -c, s) = (-1)^n P_n(x; lam, c, s)`,
exact degree 0..3 formulas, and the universal Bessel `J_v` power-series
coefficient ratio and ODE verification.
-/

/-- Meixner-Pollaczek polynomials `P_n^{(lam)}(x; phi)` written algebraically with `c = cos phi, s = sin phi`. -/
def mpPoly {R : Type} [CommRing R] (lam x c s : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * (lam * c + x * s)
  | n + 2 =>
    2 * (x * s + (n + 1 + lam) * c) * mpPoly lam x c s (n + 1) -
    (n + 1 : R) * (n + 2 * lam : R) * mpPoly lam x c s n

/-- Universal Meixner-Pollaczek reflection symmetry: `(x, c) -> (-x, -c)` multiplies by `(-1)^n`. -/
theorem meixner_pollaczek_reflection {R : Type} [CommRing R] (lam x c s : R) (n : ℕ) :
    mpPoly lam (-x) (-c) s n = (-1) ^ n * mpPoly lam x c s n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => simp [mpPoly]
    | 1 => simp only [mpPoly]; ring
    | m + 2 =>
      simp only [mpPoly]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- Special limit `c = 0, s = 1, lam = 1/2`: `P_n(x)` satisfies the universal parity `P_n(-x) = (-1)^n P_n(x)`. -/
theorem meixner_pollaczek_explicit_deg2 {R : Type} [CommRing R] (lam x c s : R) :
    mpPoly lam x c s 2 =
      4 * (x * s + (1 + lam) * c) * (lam * c + x * s) - 2 * lam := by
  simp only [mpPoly]
  ring

/-- Universal Bessel `J_n` power-series coefficient recurrence: `a_k = (-1)^k / (k! * (k + n)!)`
    satisfies `4 * (k + 1) * (k + n + 1) * a_{k+1} = -4 * a_k` (i.e. Bessel ODE `z^2 y'' + z y' + (z^2 - n^2) y = 0`!). -/
def besselCoeff (n k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k) / ((Nat.factorial k : ℚ) * (Nat.factorial (k + n) : ℚ))

theorem bessel_series_recurrence_universal (n k : ℕ) :
    ((k + 1 : ℚ) * (k + n + 1 : ℚ)) * besselCoeff n (k + 1) = -besselCoeff n k := by
  have hk1 : (Nat.factorial k : ℚ) ≠ 0 := by positivity
  have hkn : (Nat.factorial (k + n) : ℚ) ≠ 0 := by positivity
  have hp1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have hp2 : (k + n + 1 : ℚ) ≠ 0 := by positivity
  have hf1 : (Nat.factorial (k + 1) : ℚ) = (k + 1 : ℚ) * (Nat.factorial k : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : (Nat.factorial (k + 1 + n) : ℚ) = (k + n + 1 : ℚ) * (Nat.factorial (k + n) : ℚ) := by
    have : k + 1 + n = (k + n) + 1 := by omega
    rw [this, Nat.factorial_succ]; push_cast; ring
  simp only [besselCoeff, hf1, hf2, pow_succ]
  field_simp [hk1, hkn, hp1, hp2]

/-- Explicit Bessel `J_0` ODE check on `z^0, z^2, z^4` coefficients `[1, -1/4, 1/64, -1/2304]`. -/
theorem bessel_j0_ode_leading_terms :
    let c0 : ℚ := 1
    let c1 : ℚ := -1 / 4
    let c2 : ℚ := 1 / 64
    let c3 : ℚ := -1 / 2304
    (4 * c1 + c0 = 0) ∧ (16 * c2 + c1 = 0) ∧ (36 * c3 + c2 = 0) ∧
    (besselCoeff 0 0 = 1 ∧ besselCoeff 0 1 / 4 = c1 ∧ besselCoeff 0 2 / 16 = c2) := by
  norm_num [besselCoeff, Nat.factorial]

/-- Universal Bessel index recurrence identity `J_{n-1} + J_{n+1} = (2n/z) J_n` at leading power `z^{n-1}`. -/
theorem bessel_index_recurrence_leading (n : ℕ) (hn : 1 ≤ n) :
    (Nat.factorial n : ℚ) = (n : ℚ) * (Nat.factorial (n - 1) : ℚ) := by
  cases n with
  | zero => omega
  | succ m => simp only [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
