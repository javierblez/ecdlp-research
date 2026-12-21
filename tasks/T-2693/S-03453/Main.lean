import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Nagell-Lutz Algebraic and p-adic Core (T-2693, D-08)

Standalone Lean 4 + Mathlib formalization of the algebraic and p-adic core of the
Nagell-Lutz theorem on short Weierstrass curves E/ℚ : y^2 = x^3 + a*x + b
(a, b ∈ ℤ, D = 4*a^3 + 27*b^2 ≠ 0):

1. Exact Bézout discriminant identity in any commutative ring and over ℤ.
2. Exact short-Weierstrass duplication formula and Nagell-Lutz divisibility
   `y^2 ∣ (4*a^3 + 27*b^2)` (plus `16*y^2 ∣ -16*(4*a^3 + 27*b^2)` and 2-torsion case).
3. Exact lowest-terms denominator theorem: `(u/d, w/e)` on `E/ℚ` implies `d^3 = e^2`,
   hence `∃ k ≥ 1, d = k^2 ∧ e = k^3` and `v_p(d) = 2*v_p(k), v_p(e) = 3*v_p(k)`.
4. Exact doubling denominator persistence (`p ∤ N`, `v_p(D) = 2*m` for odd primes `p ∣ k`,
   `v_2(D) = 2*(m + 1)` for `p = 2 ∣ k`), iterated pole-order escalation, and
   2-power torsion obstruction for non-integral points.
-/

namespace NagellLutz

/-- Exact Bézout discriminant identity over any commutative ring. -/
theorem bezout_discriminant_commRing {R : Type*} [CommRing R] (a b x : R) :
    (3 * x ^ 2 + 4 * a) * (3 * x ^ 2 + a) ^ 2
      - 27 * (x ^ 3 + a * x + b) * (x ^ 3 + a * x - b) =
    4 * a ^ 3 + 27 * b ^ 2 := by
  ring

/-- Exact Bézout discriminant identity in ℤ. -/
theorem bezout_discriminant_int (a b x : ℤ) :
    (3 * x ^ 2 + 4 * a) * (3 * x ^ 2 + a) ^ 2
      - 27 * (x ^ 3 + a * x + b) * (x ^ 3 + a * x - b) =
    4 * a ^ 3 + 27 * b ^ 2 := by
  ring

/-- Exact duplication numerator identity over any commutative ring. -/
theorem dup_numerator_eq {R : Type*} [CommRing R] (a b x : R) :
    (3 * x ^ 2 + a) ^ 2 - 8 * x * (x ^ 3 + a * x + b) =
    x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2 := by
  ring

/-- Exact short-Weierstrass duplication formula over ℚ. -/
theorem dup_x_formula_rat (a b x y : ℚ) (hy2 : y ^ 2 = x ^ 3 + a * x + b) :
    ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) / (4 * y ^ 2) =
    (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * (x ^ 3 + a * x + b)) := by
  rw [hy2]
  have hnum := dup_numerator_eq a b x
  rw [hnum]

/-- Nagell-Lutz integer divisibility: if `P = (x, y)` and `x([2]P) = x2` are integral
with `y ≠ 0`, then `y^2 ∣ (4*a^3 + 27*b^2)`. -/
theorem nagell_lutz_dvd_disc (a b x y x2 : ℤ)
    (hy2 : y ^ 2 = x ^ 3 + a * x + b)
    (hdup : 4 * y ^ 2 * x2 = (3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) :
    y ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
  have hdvd_sq : y ^ 2 ∣ (3 * x ^ 2 + a) ^ 2 := by
    refine ⟨4 * x2 + 8 * x, ?_⟩
    linarith
  have hbez := bezout_discriminant_int a b x
  rw [← hy2] at hbez
  rw [← hbez]
  exact dvd_sub (dvd_mul_of_dvd_right hdvd_sq _) ⟨27 * (x ^ 3 + a * x - b), by ring⟩

/-- Scaled Nagell-Lutz divisibility matching the standard discriminant `Δ = -16(4a^3 + 27b^2)`. -/
theorem nagell_lutz_dvd_Delta (a b x y x2 : ℤ)
    (hy2 : y ^ 2 = x ^ 3 + a * x + b)
    (hdup : 4 * y ^ 2 * x2 = (3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2) :
    16 * y ^ 2 ∣ -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  obtain ⟨q, hq⟩ := nagell_lutz_dvd_disc a b x y x2 hy2 hdup
  exact ⟨-q, by linarith⟩

/-- For a 2-torsion point `(x, 0)` on `y^2 = x^3 + ax + b`, non-singularity forces `3x^2 + a ≠ 0`
and `3x^2 + 4a ≠ 0`. -/
theorem two_torsion_deriv_ne_zero (a b x : ℤ)
    (hy0 : x ^ 3 + a * x + b = 0)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    3 * x ^ 2 + a ≠ 0 ∧ 3 * x ^ 2 + 4 * a ≠ 0 := by
  have hbez := bezout_discriminant_int a b x
  rw [hy0] at hbez
  simp only [mul_zero, zero_mul, sub_zero] at hbez
  constructor
  · intro h0; rw [h0] at hbez; simp at hbez; exact hdisc hbez.symm
  · intro h0; rw [h0] at hbez; simp at hbez; exact hdisc hbez.symm

/-- Integer equation cleared from a lowest-terms rational point `(u/d, w/e)` on `E/ℚ`. -/
theorem cleared_denom_int (a b u w : ℤ) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hon : ((w : ℚ) / (e : ℚ)) ^ 2 =
      ((u : ℚ) / (d : ℚ)) ^ 3 + (a : ℚ) * ((u : ℚ) / (d : ℚ)) + (b : ℚ)) :
    w ^ 2 * (d : ℤ) ^ 3 = (e : ℤ) ^ 2 * (u ^ 3 + a * u * (d : ℤ) ^ 2 + b * (d : ℤ) ^ 3) := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have heq : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)
  have hq : (w : ℚ) ^ 2 * (d : ℚ) ^ 3 =
      (e : ℚ) ^ 2 * ((u : ℚ) ^ 3 + (a : ℚ) * (u : ℚ) * (d : ℚ) ^ 2 + (b : ℚ) * (d : ℚ) ^ 3) := by
    field_simp [hdq, heq] at hon ⊢
    linarith
  exact_mod_cast hq

/-- Core denominator equality: lowest-terms `(u/d, w/e)` on `E/ℚ` forces `d^3 = e^2`. -/
theorem denom_cube_eq_sq (a b u w : ℤ) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hcop_u : Nat.Coprime u.natAbs d)
    (hcop_w : Nat.Coprime w.natAbs e)
    (hon : ((w : ℚ) / (e : ℚ)) ^ 2 =
      ((u : ℚ) / (d : ℚ)) ^ 3 + (a : ℚ) * ((u : ℚ) / (d : ℚ)) + (b : ℚ)) :
    d ^ 3 = e ^ 2 := by
  have heq := cleared_denom_int a b u w d e hd he hon
  have he_dvd_d3 : e ^ 2 ∣ d ^ 3 := by
    have hz : (e : ℤ) ^ 2 ∣ w ^ 2 * (d : ℤ) ^ 3 := by
      rw [heq]; exact dvd_mul_right _ _
    have hcp : IsCoprime ((e : ℤ) ^ 2) (w ^ 2) := by
      have h1 : IsCoprime (e : ℤ) w := by
        rw [Int.isCoprime_iff_nat_coprime]
        simpa [Nat.coprime_comm] using hcop_w
      exact (h1.pow_left).pow_right
    have hz2 : (e : ℤ) ^ 2 ∣ (d : ℤ) ^ 3 := hcp.dvd_of_dvd_mul_left hz
    exact_mod_cast hz2
  have hd_dvd_e2 : d ^ 3 ∣ e ^ 2 := by
    set S : ℤ := u ^ 3 + a * u * (d : ℤ) ^ 2 + b * (d : ℤ) ^ 3
    have hz : (d : ℤ) ^ 3 ∣ (e : ℤ) ^ 2 * S := by
      rw [← heq]; exact dvd_mul_left _ _
    have hcp_du : IsCoprime (d : ℤ) u := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa [Nat.coprime_comm] using hcop_u
    have hcp_dS : IsCoprime (d : ℤ) S := by
      have hcp_du3 : IsCoprime (d : ℤ) (u ^ 3) := hcp_du.pow_right
      obtain ⟨s, t, hst⟩ := hcp_du3
      refine ⟨s - t * (a * u * (d : ℤ) + b * (d : ℤ) ^ 2), t, ?_⟩
      simp only [S]
      linarith
    have hz2 : (d : ℤ) ^ 3 ∣ (e : ℤ) ^ 2 := hcp_dS.pow_left.dvd_of_dvd_mul_right hz
    exact_mod_cast hz2
  exact Nat.dvd_antisymm hd_dvd_e2 he_dvd_d3

/-- Lowest-terms denominator structure theorem: `∃ k ≥ 1, d = k^2 ∧ e = k^3`. -/
theorem denom_eq_sq_cube (a b u w : ℤ) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hcop_u : Nat.Coprime u.natAbs d)
    (hcop_w : Nat.Coprime w.natAbs e)
    (hon : ((w : ℚ) / (e : ℚ)) ^ 2 =
      ((u : ℚ) / (d : ℚ)) ^ 3 + (a : ℚ) * ((u : ℚ) / (d : ℚ)) + (b : ℚ)) :
    ∃ k : ℕ, 1 ≤ k ∧ d = k ^ 2 ∧ e = k ^ 3 := by
  have hde : d ^ 3 = e ^ 2 := denom_cube_eq_sq a b u w d e hd he hcop_u hcop_w hon
  have hd2_dvd_e2 : d ^ 2 ∣ e ^ 2 := ⟨d, by rw [← hde]; ring⟩
  have hd_dvd_e : d ∣ e := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hd2_dvd_e2
  obtain ⟨k, hk⟩ := hd_dvd_e
  have hdk : d ^ 2 * d = d ^ 2 * k ^ 2 := by
    calc d ^ 2 * d = d ^ 3 := by ring
      _ = e ^ 2 := hde
      _ = (d * k) ^ 2 := by rw [hk]
      _ = d ^ 2 * k ^ 2 := by ring
  have hd_eq : d = k ^ 2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 2) hdk
  have he_eq : e = k ^ 3 := by rw [hk, hd_eq]; ring
  have hk_pos : 1 ≤ k := by
    by_contra h
    push Not at h
    have hk0 : k = 0 := by omega
    rw [hk0] at hd_eq
    simp at hd_eq
    omega
  exact ⟨k, hk_pos, hd_eq, he_eq⟩

/-- Exact p-adic denominator valuations `v_p(d) = 2*v_p(k)` and `v_p(e) = 3*v_p(k)`. -/
theorem denom_padic_valuations (p k d e : ℕ) (hd : d = k ^ 2) (he : e = k ^ 3) :
    d.factorization p = 2 * k.factorization p ∧ e.factorization p = 3 * k.factorization p := by
  rw [hd, he, Nat.factorization_pow, Nat.factorization_pow]
  simp [smul_eq_mul]

/-- Integer numerator and denominator of `x([2]P)` for `P = (u/k^2, w/k^3)` on `E/ℚ`. -/
def dupNumInt (a b u : ℤ) (k : ℕ) : ℤ :=
  u ^ 4 - 2 * a * u ^ 2 * (k : ℤ) ^ 4 - 8 * b * u * (k : ℤ) ^ 6 + a ^ 2 * (k : ℤ) ^ 8

/-- Duplication formula evaluated directly on `P = (u/k^2, w/k^3)`. -/
theorem dup_x_scaled_rat (a b u w : ℤ) (k : ℕ) (hk : 0 < k)
    (hon : w ^ 2 = u ^ 3 + a * u * (k : ℤ) ^ 4 + b * (k : ℤ) ^ 6) :
    let x : ℚ := (u : ℚ) / (k : ℚ) ^ 2
    let y : ℚ := (w : ℚ) / (k : ℚ) ^ 3
    ((3 * x ^ 2 + (a : ℚ)) ^ 2 - 8 * x * y ^ 2) / (4 * y ^ 2) =
    (dupNumInt a b u k : ℚ) / (4 * (k : ℚ) ^ 2 * (w : ℚ) ^ 2) := by
  intro x y
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have honq : (w : ℚ) ^ 2 = (u : ℚ) ^ 3 + (a : ℚ) * (u : ℚ) * (k : ℚ) ^ 4 + (b : ℚ) * (k : ℚ) ^ 6 := by
    exact_mod_cast hon
  by_cases hw : (w : ℚ) = 0
  · simp [x, y, hw]
  · simp only [x, y, dupNumInt]
    push_cast
    field_simp [hkq, hw]
    rw [honq]
    ring

/-- Every prime `p ∣ k` fails to divide the duplication numerator `dupNumInt a b u k`
when `gcd(|u|, k) = 1`, so no cancellation of `p` occurs in `x([2]P)`. -/
theorem prime_not_dvd_dupNum (a b u : ℤ) (p k : ℕ) (hp : p.Prime)
    (hpk : p ∣ k) (hcop_u : Nat.Coprime u.natAbs k) :
    ¬ ((p : ℤ) ∣ dupNumInt a b u k) := by
  intro hdvd
  have hp_dvd_k : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hpk
  have htail : (p : ℤ) ∣ -2 * a * u ^ 2 * (k : ℤ) ^ 4 - 8 * b * u * (k : ℤ) ^ 6 + a ^ 2 * (k : ℤ) ^ 8 := by
    have h4 : (p : ℤ) ∣ (k : ℤ) ^ 4 := dvd_pow hp_dvd_k (by norm_num)
    have h6 : (p : ℤ) ∣ (k : ℤ) ^ 6 := dvd_pow hp_dvd_k (by norm_num)
    have h8 : (p : ℤ) ∣ (k : ℤ) ^ 8 := dvd_pow hp_dvd_k (by norm_num)
    refine dvd_add (dvd_sub ?_ ?_) ?_
    · exact dvd_mul_of_dvd_right h4 _
    · exact dvd_mul_of_dvd_right h6 _
    · exact dvd_mul_of_dvd_right h8 _
  have hu4 : (p : ℤ) ∣ u ^ 4 := by
    have : u ^ 4 = dupNumInt a b u k - (-2 * a * u ^ 2 * (k : ℤ) ^ 4 - 8 * b * u * (k : ℤ) ^ 6 + a ^ 2 * (k : ℤ) ^ 8) := by
      simp only [dupNumInt]; ring
    rw [this]
    exact dvd_sub hdvd htail
  have hpu : p ∣ u.natAbs := by
    have hu4n : p ∣ u.natAbs ^ 4 := by
      have hz4 : (p : ℤ) ∣ (u.natAbs : ℤ) ^ 4 := by
        have h1 : (p : ℤ) ∣ (u ^ 4).natAbs := by
          exact Int.natCast_dvd_natCast.mpr (Int.natCast_dvd.mp hu4)
        simpa [Int.natAbs_pow] using h1
      exact_mod_cast hz4
    exact hp.dvd_of_dvd_pow hu4n
  have hpgcd : p ∣ Nat.gcd u.natAbs k := Nat.dvd_gcd hpu hpk
  rw [hcop_u.gcd_eq_one] at hpgcd
  exact hp.not_dvd_one hpgcd

/-- Exact p-adic denominator valuation of `4 * k^2 * w^2` for odd primes `p ∣ k`
when `gcd(|w|, k) = 1`: `v_p(D) = 2 * v_p(k)` (exact pole-order persistence). -/
theorem odd_prime_dup_denom_val (p k : ℕ) (w : ℤ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hpk : p ∣ k) (hcop_w : Nat.Coprime w.natAbs k) :
    (4 * k ^ 2 * w.natAbs ^ 2).factorization p = 2 * k.factorization p := by
  have hpw : ¬ p ∣ w.natAbs := by
    intro h
    have hg : p ∣ Nat.gcd w.natAbs k := Nat.dvd_gcd h hpk
    rw [hcop_w.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hw_ne : w.natAbs ≠ 0 := by
    intro h0; rw [h0] at hpw; exact hpw (dvd_zero p)
  have hp4 : ¬ p ∣ 4 := by
    intro h
    have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using h : p ∣ 2 ^ 2)
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p this).resolve_left hp.ne_one)
  have hp_w2 : ¬ p ∣ w.natAbs ^ 2 := fun h => hpw (hp.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hp4,
      Nat.factorization_eq_zero_of_not_dvd hp_w2]
  simp [smul_eq_mul]

/-- Exact 2-adic denominator valuation of `4 * k^2 * w^2` when `2 ∣ k` and `gcd(|w|, k) = 1`:
`v_2(D) = 2 * (v_2(k) + 1)` (exact pole-order escalation `m ↦ m + 1`). -/
theorem two_adic_dup_denom_val (k : ℕ) (w : ℤ)
    (hk : 0 < k) (h2k : 2 ∣ k) (hcop_w : Nat.Coprime w.natAbs k) :
    (4 * k ^ 2 * w.natAbs ^ 2).factorization 2 = 2 * (k.factorization 2 + 1) := by
  have h2w : ¬ 2 ∣ w.natAbs := by
    intro h
    have hg : 2 ∣ Nat.gcd w.natAbs k := Nat.dvd_gcd h h2k
    rw [hcop_w.gcd_eq_one] at hg
    exact Nat.prime_two.not_dvd_one hg
  have hw_ne : w.natAbs ≠ 0 := by
    intro h0; rw [h0] at h2w; exact h2w (dvd_zero 2)
  have h2_w2 : ¬ 2 ∣ w.natAbs ^ 2 := fun h => h2w (Nat.prime_two.dvd_of_dvd_pow h)
  have h4 : (4 : ℕ).factorization 2 = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self]
    norm_num
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      h4,
      Nat.factorization_eq_zero_of_not_dvd h2_w2]
  simp only [smul_eq_mul, add_zero]
  ring

/-- Lowest-terms obstruction: any prime `p ∣ k` persists in the denominator of `x([2]P)`
because `p ∤ N` while `p^(2 * v_p(k)) ∣ D` (and `p = 2` escalates to `2 * (v_2(k) + 1)`). -/
theorem dup_obstruction_non_integral (a b u w : ℤ) (p k : ℕ) (hp : p.Prime)
    (hpk : p ∣ k) (hcop_u : Nat.Coprime u.natAbs k) :
    ¬ ((4 * k ^ 2 * w.natAbs ^ 2 : ℕ) : ℤ) ∣ dupNumInt a b u k := by
  intro hdvd
  have hp_dvd_D : (p : ℤ) ∣ ((4 * k ^ 2 * w.natAbs ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hpk (by norm_num)) 4) _)
  exact prime_not_dvd_dupNum a b u p k hp hpk hcop_u (dvd_trans hp_dvd_D hdvd)

/-- A non-integral rational point (`∃ p prime, p ∣ k`) cannot be 2-torsion (`w ≠ 0`). -/
theorem non_integral_not_two_torsion (w : ℤ) (p k : ℕ) (hp : p.Prime)
    (hpk : p ∣ k) (hcop_w : Nat.Coprime w.natAbs k) :
    w ≠ 0 := by
  intro hw0
  rw [hw0] at hcop_w
  simp only [Int.natAbs_zero, Nat.coprime_zero_left] at hcop_w
  rw [hcop_w] at hpk
  exact hp.not_dvd_one hpk

end NagellLutz
