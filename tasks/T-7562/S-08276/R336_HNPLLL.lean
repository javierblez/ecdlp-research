import Mathlib.Tactic

namespace ECDLP.R336LLL

/-- HNP Minkowski threshold: `B^m < r^(m-1)` implies `r * B^m < r^m`.
For biased MSB-zero nonces `B ≈ r / 2^ell`, this is equivalent to
`m*ell > log2 r`. -/
theorem hnp_minkowski_threshold (r B m : ℕ) (hr : 0 < r) (hm : 1 ≤ m)
    (hsmall : B ^ m < r ^ (m - 1)) :
    r * B ^ m < r ^ m := by
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  calc
    r * B ^ m < r * r ^ (m - 1) :=
      Nat.mul_lt_mul_of_pos_left hsmall hr
    _ = r ^ m := by
      conv_rhs => rw [hm_eq]
      rw [pow_succ]
      ring

/-- Kannan-embedding squared-norm bound:
`sum_i k_i^2 + w_d^2 + B^2 <= (m+2) B^2` when all m nonce coordinates and
the target coordinate are bounded by `B^2`. -/
theorem kannan_sq_norm_bound (m : ℕ) (B : ℤ) (k : Fin m → ℤ) (wd : ℤ)
    (hk : ∀ i : Fin m, (k i) ^ 2 ≤ B ^ 2)
    (hwd : wd ^ 2 ≤ B ^ 2) :
    (∑ i : Fin m, (k i) ^ 2) + wd ^ 2 + B ^ 2 ≤
      ((m : ℤ) + 2) * B ^ 2 := by
  have hsum : ∑ i : Fin m, (k i) ^ 2 ≤ ∑ _i : Fin m, B ^ 2 :=
    Finset.sum_le_sum (fun i _ => hk i)
  have hsum_eq : (∑ _i : Fin m, B ^ 2) = (m : ℤ) * B ^ 2 := by simp
  rw [hsum_eq] at hsum
  nlinarith [hsum, hwd]

/-- ECDSA-to-HNP congruence from `s*k = h + R*d`. -/
theorem ecdsa_signature_congruence (r s R d h k : ℤ)
    (hEq : s * k = h + R * d) :
    r ∣ (s * k - (h + R * d)) := by
  have hzero : s * k - (h + R * d) = 0 := by linarith
  simp [hzero]

/-- Uniqueness of nonce modulo r for a fixed candidate key when
`r ∣ (s*s_inv - 1)`. -/
theorem hnp_nonce_unique (r s s_inv h R d k1 k2 : ℤ)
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

/-- Packaged LLL HNP support. -/
theorem main (r B m : ℕ) (hr : 0 < r) (hm : 1 ≤ m)
    (hsmall : B ^ m < r ^ (m - 1))
    (mz : ℕ) (Bz : ℤ) (k : Fin mz → ℤ) (wd : ℤ)
    (hk : ∀ i : Fin mz, (k i) ^ 2 ≤ Bz ^ 2) (hwd : wd ^ 2 ≤ Bz ^ 2) :
    (r * B ^ m < r ^ m) ∧
    ((∑ i : Fin mz, (k i) ^ 2) + wd ^ 2 + Bz ^ 2 ≤
      ((mz : ℤ) + 2) * Bz ^ 2) := by
  exact ⟨hnp_minkowski_threshold r B m hr hm hsmall,
    kannan_sq_norm_bound mz Bz k wd hk hwd⟩

end ECDLP.R336LLL
