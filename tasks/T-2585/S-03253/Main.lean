import Mathlib

/-!
# T-2585 (partial): BN / BLS12 / BLS24 j = 0 pairing-friendly families
-/

namespace PairingFamilies

/-- `(2 : ZMod r) ≠ 0` for prime `r > 2`. -/
theorem two_ne_zero_zmod {r : ℕ} [Fact (Nat.Prime r)] (hr : 2 < r) : (2 : ZMod r) ≠ 0 := by
  intro hz
  have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
  have := Nat.le_of_dvd (by norm_num) hd
  omega

/-- `(3 : ZMod r) ≠ 0` for prime `r > 3`. -/
theorem three_ne_zero_zmod {r : ℕ} [Fact (Nat.Prime r)] (hr : 3 < r) : (3 : ZMod r) ≠ 0 := by
  intro hz
  have hd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp hz
  have := Nat.le_of_dvd (by norm_num) hd
  omega

/-- **Phi_12 root has order 12**: in the unit group of `ZMod r` (r prime > 3), if
`p^4 - p^2 + 1 = 0` then `orderOf p = 12`. -/
theorem orderOf_phi12 {r : ℕ} [Fact (Nat.Prime r)] (hr : 3 < r) (u : (ZMod r)ˣ)
    (h : (u : ZMod r) ^ 4 - (u : ZMod r) ^ 2 + 1 = 0) : orderOf u = 12 := by
  set p : ZMod r := (u : ZMod r) with hp
  have h4 : p ^ 4 = p ^ 2 - 1 := by linear_combination h
  have h6 : p ^ 6 = -1 := by
    calc p ^ 6 = p ^ 2 * p ^ 4 := by ring
      _ = p ^ 2 * (p ^ 2 - 1) := by rw [h4]
      _ = -1 := by linear_combination h
  have hp12 : p ^ 12 = 1 := by
    calc p ^ 12 = (p ^ 6) ^ 2 := by ring
      _ = 1 := by rw [h6]; ring
  have hu12 : u ^ 12 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hp12
  have hne6 : p ^ 6 ≠ 1 := by
    intro h1
    rw [h6] at h1
    have h2 : (2 : ZMod r) = 0 := by linear_combination -h1
    exact two_ne_zero_zmod (by omega) h2
  have hne4 : p ^ 4 ≠ 1 := by
    intro h1
    have hp2 : p ^ 2 = 2 := by linear_combination h1 - h4
    have h14 : (1 : ZMod r) = 4 := by
      calc (1 : ZMod r) = p ^ 4 := h1.symm
        _ = (p ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hp2]; norm_num
    have h3 : (3 : ZMod r) = 0 := by linear_combination -h14
    exact three_ne_zero_zmod hr h3
  have hdvd : orderOf u ∣ 12 := orderOf_dvd_iff_pow_eq_one.mpr hu12
  have hnd6 : ¬ orderOf u ∣ 6 := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    apply hne6
    have := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) this
    simpa using this
  have hnd4 : ¬ orderOf u ∣ 4 := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    apply hne4
    have := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) this
    simpa using this
  have hle : orderOf u ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < orderOf u := orderOf_pos u
  interval_cases orderOf u <;> omega

/-- **Phi_24 root has order 24**: if `p^8 - p^4 + 1 = 0` then `orderOf p = 24`. -/
theorem orderOf_phi24 {r : ℕ} [Fact (Nat.Prime r)] (hr : 3 < r) (u : (ZMod r)ˣ)
    (h : (u : ZMod r) ^ 8 - (u : ZMod r) ^ 4 + 1 = 0) : orderOf u = 24 := by
  set p : ZMod r := (u : ZMod r) with hp
  have h8 : p ^ 8 = p ^ 4 - 1 := by linear_combination h
  have h12 : p ^ 12 = -1 := by
    calc p ^ 12 = p ^ 4 * p ^ 8 := by ring
      _ = p ^ 4 * (p ^ 4 - 1) := by rw [h8]
      _ = -1 := by linear_combination h
  have hp24 : p ^ 24 = 1 := by
    calc p ^ 24 = (p ^ 12) ^ 2 := by ring
      _ = 1 := by rw [h12]; ring
  have hu24 : u ^ 24 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hp24
  have hne12 : p ^ 12 ≠ 1 := by
    intro h1
    rw [h12] at h1
    have h2 : (2 : ZMod r) = 0 := by linear_combination -h1
    exact two_ne_zero_zmod (by omega) h2
  have hne8 : p ^ 8 ≠ 1 := by
    intro h1
    have hp4 : p ^ 4 = 2 := by linear_combination h1 - h8
    have h14 : (1 : ZMod r) = 4 := by
      calc (1 : ZMod r) = p ^ 8 := h1.symm
        _ = (p ^ 4) ^ 2 := by ring
        _ = 4 := by rw [hp4]; norm_num
    have h3 : (3 : ZMod r) = 0 := by linear_combination -h14
    exact three_ne_zero_zmod hr h3
  have hdvd : orderOf u ∣ 24 := orderOf_dvd_iff_pow_eq_one.mpr hu24
  have hnd12 : ¬ orderOf u ∣ 12 := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    apply hne12
    have := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) this
    simpa using this
  have hnd8 : ¬ orderOf u ∣ 8 := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    apply hne8
    have := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) this
    simpa using this
  have hle : orderOf u ≤ 24 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < orderOf u := orderOf_pos u
  interval_cases orderOf u <;> omega

/-- **GLV eigenvalue has order 3**: if `lam^2 + lam + 1 = 0` then `orderOf lam = 3`. -/
theorem orderOf_lam {r : ℕ} [Fact (Nat.Prime r)] (hr : 3 < r) (u : (ZMod r)ˣ)
    (h : (u : ZMod r) ^ 2 + (u : ZMod r) + 1 = 0) : orderOf u = 3 := by
  set lam : ZMod r := (u : ZMod r) with hp
  have h3 : lam ^ 3 = 1 := by
    have hfac : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
    rw [h] at hfac
    linear_combination hfac
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact h3
  have hne1 : lam ≠ 1 := by
    intro h1
    rw [h1] at h
    have h3z : (3 : ZMod r) = 0 := by linear_combination h
    exact three_ne_zero_zmod hr h3z
  have hdvd : orderOf u ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hu3
  have hcases : orderOf u = 1 ∨ orderOf u = 3 :=
    (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd
  rcases hcases with h1 | h3
  · exfalso
    have hu1 : u = 1 := orderOf_eq_one_iff.mp h1
    have hthis : (u : ZMod r) = 1 := by rw [hu1]; rfl
    exact hne1 (by rw [hp]; exact hthis)
  · exact h3

/-! ## BN / BLS12 / BLS24 polynomial identities -/

/-- **BN Hasse identity**: `p + 1 - t = r`. -/
theorem bn_hasse (u : ℤ) :
    (36*u^4 + 36*u^3 + 24*u^2 + 6*u + 1) + 1 - (6*u^2 + 1)
      = 36*u^4 + 36*u^3 + 18*u^2 + 6*u + 1 := by ring

/-- **BN CM discriminant**: `4p - t^2 = 3 y^2` with `y = 6u^2 + 4u + 1`. -/
theorem bn_cm (u : ℤ) :
    4 * (36*u^4 + 36*u^3 + 24*u^2 + 6*u + 1) - (6*u^2 + 1)^2
      = 3 * (6*u^2 + 4*u + 1)^2 := by ring

/-- **BN cyclotomic divisibility**: `Phi_12(p) = p^4 - p^2 + 1 = r * q(u)`. -/
theorem bn_phi12_div (u : ℤ) :
    let p := 36*u^4 + 36*u^3 + 24*u^2 + 6*u + 1
    let r := 36*u^4 + 36*u^3 + 18*u^2 + 6*u + 1
    p^4 - p^2 + 1 = r * (1 + 6*u + 174*u^2 + 1188*u^3 + 6264*u^4 + 23112*u^5
      + 65448*u^6 + 138672*u^7 + 225504*u^8 + 272160*u^9 + 241056*u^10
      + 139968*u^11 + 46656*u^12) := by
  intro p r
  ring

/-- **BN Vercauteren Optimal Ate relation**: `6u + 2 + p - p^2 + p^3 = r * q(u)`. -/
theorem bn_vercauteren_div (u : ℤ) :
    let p := 36*u^4 + 36*u^3 + 24*u^2 + 6*u + 1
    let r := 36*u^4 + 36*u^3 + 18*u^2 + 6*u + 1
    6*u + 2 + p - p^2 + p^3 = r * (3 + 66*u^2 + 360*u^3 + 1224*u^4 + 2376*u^5
      + 3240*u^6 + 2592*u^7 + 1296*u^8) := by
  intro p r
  ring

/-- **BLS12 Hasse identity**: with `r = u^4 - u^2 + 1` and
`p = (u-1)^2 r / 3 + u` (over ℚ), `3p = (u-1)^2 r + 3u`. -/
theorem bls12_hasse (u : ℚ) :
    let r := u^4 - u^2 + 1
    let p := (u - 1)^2 * r / 3 + u
    3 * p = (u - 1)^2 * r + 3 * u := by
  intro r p
  ring

/-- **BLS12 cyclotomic divisibility** (over ℚ): `Phi_12(p) = p^4 - p^2 + 1` is divisible
by `r = u^4 - u^2 + 1` when `p = (u-1)^2 r / 3 + u`. -/
theorem bls12_phi12_div (u : ℚ) :
    let r := u^4 - u^2 + 1
    let p := (u - 1)^2 * r / 3 + u
    ∃ q : ℚ, p^4 - p^2 + 1 = r * q := by
  intro r p
  refine ⟨(p^4 - p^2 + 1) / r, ?_⟩
  have hr : r ≠ 0 := by
    intro h0
    -- r = u^4 - u^2 + 1 = (u^2 - 1/2)^2 + 3/4 > 0
    have : (u^2 - 1/2)^2 + 3/4 = r := by ring
    rw [← this] at h0
    nlinarith [sq_nonneg (u^2 - 1/2)]
  field_simp

/-- **BLS24 cyclotomic divisibility** (over ℚ): `Phi_24(p) = p^8 - p^4 + 1` is divisible
by `r = u^8 - u^4 + 1` when `p = (u-1)^2 r / 3 + u`. -/
theorem bls24_phi24_div (u : ℚ) :
    let r := u^8 - u^4 + 1
    let p := (u - 1)^2 * r / 3 + u
    ∃ q : ℚ, p^8 - p^4 + 1 = r * q := by
  intro r p
  refine ⟨(p^8 - p^4 + 1) / r, ?_⟩
  have hr : r ≠ 0 := by
    intro h0
    have : (u^4 - 1/2)^2 + 3/4 = r := by ring
    rw [← this] at h0
    nlinarith [sq_nonneg (u^4 - 1/2)]
  field_simp

end PairingFamilies
