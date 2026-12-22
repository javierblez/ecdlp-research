import Mathlib.Tactic

/-!
# Barrett Reduction, Wiener Attack, Hastad Broadcast, and Shamir Secret Sharing

Five applied-cryptography and arithmetic theorems:
1. Barrett modular reduction error bound x - qhat * m < 3 * m.
2. Wiener RSA continued-fraction approximation gap e/phi - k/d = 1/(d*phi).
3. Shamir (2, n) threshold Lagrange reconstruction identity over any field.
4. Franklin-Reiter linear related-message difference identity.
5. Hastad cube-factorization identity for low-exponent RSA broadcasting.
-/

namespace J0BarrettWienerHastadShamir

/-- Barrett modular reduction quotient estimate within 2 leaves remainder below 3*m. -/
theorem barrett_quotient_error_bound (x m q qhat : ℕ)
    (hdiv : q = x / m) (hhi : q ≤ qhat + 2) (hm : 0 < m) :
    x - qhat * m < 3 * m := by
  have hmod : x < (q + 1) * m := by
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.mod_lt x hm
    rw [← hdiv] at h1
    nlinarith
  have h3 : (q + 1) * m ≤ (qhat + 3) * m := Nat.mul_le_mul_right m (by omega)
  have hlt : x < qhat * m + 3 * m := by
    have heq : (qhat + 3) * m = qhat * m + 3 * m := by ring
    exact heq ▸ lt_of_lt_of_le hmod h3
  omega

/-- Wiener small-d RSA equation e*d - k*phi = 1 gives exact gap e/phi - k/d = 1/(d*phi). -/
theorem wiener_continued_fraction_gap {K : Type*} [Field K]
    (e d k phi : K) (hd : d ≠ 0) (hphi : phi ≠ 0) (h : e * d - k * phi = 1) :
    e / phi - k / d = 1 / (d * phi) := by
  field_simp [hd, hphi]
  linear_combination h

/-- Shamir (2, n) secret sharing Lagrange interpolation recovers secret s from any 2 shares. -/
theorem shamir_two_share_recovery {K : Type*} [Field K]
    (s a1 x1 x2 : K) (hne : x1 ≠ x2) :
    (s + a1 * x1) * (-x2 / (x1 - x2)) + (s + a1 * x2) * (-x1 / (x2 - x1)) = s := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [h12, h21]
  ring

/-- Franklin-Reiter related-message affine polynomial cancellation for cubic RSA. -/
theorem franklin_reiter_cubic_diff {K : Type*} [CommRing K] (m b : K) :
    (m + b) ^ 3 - m ^ 3 = b * (3 * m ^ 2 + 3 * m * b + b ^ 2) := by
  ring

/-- Hastad broadcast RSA cubic difference and sum factorizations. -/
theorem hastad_cubic_identities {K : Type*} [CommRing K] (x y : K) :
    x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) ∧
    x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by
  exact ⟨by ring, by ring⟩

end J0BarrettWienerHastadShamir
