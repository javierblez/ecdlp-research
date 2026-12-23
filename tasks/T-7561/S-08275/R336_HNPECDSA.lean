import Mathlib.Tactic

namespace ECDLP.R336

/-- ECDSA-to-HNP congruence: from the exact signing equation
`s*k = h + R*d`, the HNP residual `s*k - (h + R*d)` is divisible by `r`
(and hence zero modulo `r`). -/
theorem ecdsa_hnp_congruence (r s R d h k : ℤ)
    (hEq : s * k = h + R * d) :
    r ∣ (s * k - (h + R * d)) ∧ (s * k - (h + R * d)) % r = 0 := by
  have hzero : s * k - (h + R * d) = 0 := by linarith
  constructor
  · simp [hzero]
  · rw [hzero]
    exact Int.zero_emod r

/-- Minkowski volume threshold: if the biased target volume satisfies
`B^m < r^(m-1)` (with `r > 0`, `m ≥ 1`), then `r * B^m < r^m`, i.e. the
short vector is below the Minkowski threshold. -/
theorem hnp_minkowski_volume_threshold (r B m : ℕ) (hr : 0 < r)
    (hm : 1 ≤ m) (hsmall : B ^ m < r ^ (m - 1)) :
    r * B ^ m < r ^ m := by
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  calc
    r * B ^ m < r * r ^ (m - 1) :=
      Nat.mul_lt_mul_of_pos_left hsmall hr
    _ = r ^ m := by
      conv_rhs => rw [hm_eq]
      rw [pow_succ]
      ring

/-- Kannan-embedding squared-norm bound: if each nonce coordinate and the
target coordinate are bounded by `B²`, then
`Σ k_i² + w_d² + B² ≤ (m + 2) B²`. -/
theorem hnp_target_norm_sq_bound (m : ℕ) (B : ℤ)
    (k : Fin m → ℤ) (wd : ℤ)
    (hk : ∀ i : Fin m, (k i) ^ 2 ≤ B ^ 2)
    (hwd : wd ^ 2 ≤ B ^ 2) :
    (∑ i : Fin m, (k i) ^ 2) + wd ^ 2 + B ^ 2 ≤
      ((m : ℤ) + 2) * B ^ 2 := by
  have hsum : ∑ i : Fin m, (k i) ^ 2 ≤ ∑ _i : Fin m, B ^ 2 :=
    Finset.sum_le_sum (fun i _ => hk i)
  have hsum_eq : (∑ _i : Fin m, B ^ 2) = (m : ℤ) * B ^ 2 := by simp
  rw [hsum_eq] at hsum
  nlinarith [hsum, hwd]

/-- Unbiased-nonce barrier: when `s,R ≠ 0` in `ZMod r` for prime `r`, the
map from candidate private key `d'` to its consistent nonce
`k' = s⁻¹(h + R d')` is a bijection of `F_r`; unbiased nonces therefore give
zero key-selection bias. -/
theorem ecdsa_unbiased_nonce_barrier (r : ℕ) [Fact (Nat.Prime r)]
    (s R h : ZMod r) (hs : s ≠ 0) (hR : R ≠ 0) :
    Function.Bijective (fun d' : ZMod r => s⁻¹ * (h + R * d')) := by
  constructor
  · intro a b hab
    have hsinv0 : s⁻¹ ≠ 0 := inv_ne_zero hs
    have h1 : h + R * a = h + R * b := by
      apply mul_left_cancel₀ hsinv0
      simpa [mul_assoc] using hab
    have hsub : R * (a - b) = 0 := by linear_combination h1
    have hab0 : a - b = 0 := (mul_eq_zero.mp hsub).resolve_left hR
    exact sub_eq_zero.mp hab0
  · intro k
    refine ⟨(s * k - h) * R⁻¹, ?_⟩
    field_simp [hs, hR]
    ring

/-- Uniqueness of the consistent nonce modulo `r` for each candidate key
`d'`: given `r ∣ (s*s_inv - 1)` and two signatures congruent to the same
key `d'`, the nonces satisfy `r ∣ (k1 - k2)`. -/
theorem hnp_nonce_unique_mod_r (r s s_inv h R d k1 k2 : ℤ)
    (hsinv : r ∣ (s * s_inv - 1))
    (h1 : r ∣ (s * k1 - (h + R * d)))
    (h2 : r ∣ (s * k2 - (h + R * d))) :
    r ∣ (k1 - k2) := by
  have hdiff : r ∣ s * (k1 - k2) := by
    have hsub := dvd_sub h1 h2
    have hrewrite : (s * k1 - (h + R * d)) -
        (s * k2 - (h + R * d)) = s * (k1 - k2) := by ring
    rwa [hrewrite] at hsub
  rcases hsinv with ⟨c, hc⟩
  rcases hdiff with ⟨q, hq⟩
  refine ⟨s_inv * q - c * (k1 - k2), ?_⟩
  calc
    k1 - k2 = s_inv * (s * (k1 - k2)) -
        (s * s_inv - 1) * (k1 - k2) := by ring
    _ = s_inv * (r * q) - (r * c) * (k1 - k2) := by rw [hq, hc]
    _ = r * (s_inv * q - c * (k1 - k2)) := by ring

/-- Packaged biased-nonce ECDSA/HNP synthesis. -/
theorem main (rN B m : ℕ) (hr : 0 < rN) (hm : 1 ≤ m)
    (hsmall : B ^ m < rN ^ (m - 1))
    (mz : ℕ) (Bz : ℤ) (k : Fin mz → ℤ) (wd : ℤ)
    (hk : ∀ i : Fin mz, (k i) ^ 2 ≤ Bz ^ 2) (hwd : wd ^ 2 ≤ Bz ^ 2)
    (r : ℤ) (s s_inv R h d k1 k2 : ℤ) (hsinv : r ∣ (s * s_inv - 1))
    (h1 : r ∣ (s * k1 - (h + R * d)))
    (h2 : r ∣ (s * k2 - (h + R * d))) :
    (rN * B ^ m < rN ^ m) ∧
    ((∑ i : Fin mz, (k i) ^ 2) + wd ^ 2 + Bz ^ 2 ≤ ((mz : ℤ) + 2) * Bz ^ 2) ∧
    (r ∣ (k1 - k2)) := by
  exact ⟨hnp_minkowski_volume_threshold rN B m hr hm hsmall,
    hnp_target_norm_sq_bound mz Bz k wd hk hwd,
    hnp_nonce_unique_mod_r r s s_inv h R d k1 k2 hsinv h1 h2⟩

end ECDLP.R336
