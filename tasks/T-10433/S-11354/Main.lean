import Mathlib

theorem cm_norm_identity (p r t c : ℤ) (h₁ : 4 * p = t ^ 2 + 3 * c ^ 2) (h₂ : r = p + 1 - t) :
    4 * r = (t - 2) ^ 2 + 3 * c ^ 2 := by
  have h₃ : 4 * r = 4 * (p + 1 - t) := by
    rw [h₂]
    <;> ring
  rw [h₃]
  have h₄ : 4 * (p + 1 - t : ℤ) = 4 * p + 4 - 4 * t := by ring
  rw [h₄]
  have h₅ : (4 : ℤ) * p = t ^ 2 + 3 * c ^ 2 := by linarith
  rw [h₅]
  ring_nf
  <;>
  (try norm_num) <;>
  (try linarith) <;>
  (try nlinarith) <;>
  (try ring_nf at * <;> nlinarith)

theorem lambda_identity (lam : ℤ) : (2 * lam + 1) ^ 2 + 3 = 4 * (lam ^ 2 + lam + 1) := by
  ring_nf
  <;>
  (try norm_num) <;>
  (try linarith) <;>
  (try nlinarith) <;>
  (try ring_nf at * <;> nlinarith)

theorem ECDLP_R1008_H1 (p r t c : ℤ) (lam : ℤ)
    (h₁ : 4 * p = t ^ 2 + 3 * c ^ 2)
    (h₂ : r = p + 1 - t)
    (hr_nat : ∃ (r_nat : ℕ), (r_nat : ℤ) = r ∧ r_nat.Prime ∧ 3 < r_nat ∧ ¬(3 ∣ r_nat)) :
    (4 * r = (t - 2) ^ 2 + 3 * c ^ 2) ∧ (6 ∣ (r.natAbs - 1)) ∧ ((2 * lam + 1) ^ 2 + 3 = 4 * (lam ^ 2 + lam + 1)) := by
  have h₃ : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2 := cm_norm_identity p r t c h₁ h₂
  have h₄ : 6 ∣ (r.natAbs - 1) := by
    obtain ⟨r_nat, hr_nat_cast, hr_prime, hr_gt_3, h3_not_dvd⟩ := hr_nat
    have h₅ : r.natAbs = r_nat := by
      have h₅₁ : (r_nat : ℤ) = r := hr_nat_cast
      have h₅₂ : r = (r_nat : ℤ) := by linarith
      rw [h₅₂]
      <;> simp [Int.natAbs_of_nonneg (by positivity : (0 : ℤ) ≤ (r_nat : ℤ))]
      <;> norm_cast
      <;> simp_all
      <;> try omega
    -- Prove that 6 ∣ r_nat - 1 using the CM norm identity
    have h₆ : (r_nat : ℤ) = r := by exact_mod_cast hr_nat_cast
    have h₇ : (4 : ℤ) * r = (t - 2) ^ 2 + 3 * c ^ 2 := h₃
    have h₈ : (r_nat : ℤ) % 3 = 1 := by
      have h₉ : ((4 : ℤ) * r) % 3 = ((t - 2) ^ 2 + 3 * c ^ 2) % 3 := by rw [h₇]
      have h₁₀ : ((4 : ℤ) * r) % 3 = (r : ℤ) % 3 := by
        norm_num [Int.mul_emod, Int.add_emod]
        <;>
        (try omega) <;>
        (try ring_nf at h₉ ⊢ <;> omega)
      have h₁₁ : ((t - 2) ^ 2 + 3 * c ^ 2 : ℤ) % 3 = ((t - 2) ^ 2 : ℤ) % 3 := by
        norm_num [Int.add_emod, Int.mul_emod, pow_two]
        <;>
        (try ring_nf at h₉ ⊢ <;> omega)
      have h₁₂ : ((t - 2) ^ 2 : ℤ) % 3 = 0 ∨ ((t - 2) ^ 2 : ℤ) % 3 = 1 := by
        have : ((t - 2) : ℤ) % 3 = 0 ∨ ((t - 2) : ℤ) % 3 = 1 ∨ ((t - 2) : ℤ) % 3 = 2 := by
          omega
        rcases this with (h | h | h) <;>
        (try {
          simp [h, pow_two, Int.mul_emod, Int.add_emod]
        }) <;>
        (try { norm_num at h ⊢ <;> omega })
      have h₁₃ : (r : ℤ) % 3 = 0 ∨ (r : ℤ) % 3 = 1 := by
        rcases h₁₂ with (h₁₂ | h₁₂) <;>
        (try {
          have h₁₄ : (r : ℤ) % 3 = 0 := by
            omega
          exact Or.inl h₁₄
        }) <;>
        (try {
          have h₁₄ : (r : ℤ) % 3 = 1 := by
            omega
          exact Or.inr h₁₄
        })
      have h₁₄ : (r_nat : ℤ) % 3 = 1 := by
        have h₁₅ : (r_nat : ℤ) = r := by exact_mod_cast hr_nat_cast
        rw [h₁₅]
        have h₁₆ : (r : ℤ) % 3 = 0 ∨ (r : ℤ) % 3 = 1 := h₁₃
        rcases h₁₆ with (h₁₆ | h₁₆)
        · -- Case: r ≡ 0 (mod 3)
          exfalso
          have h₁₇ : (3 : ℤ) ∣ r := by
            omega
          have h₁₈ : (3 : ℕ) ∣ r_nat := by
            norm_cast at h₁₇ ⊢
            <;>
            (try omega) <;>
            (try simp_all [Int.coe_nat_dvd_left])
            <;>
            (try omega)
          have h₁₉ : ¬(3 ∣ r_nat) := h3_not_dvd
          exact h₁₉ h₁₈
        · -- Case: r ≡ 1 (mod 3)
          exact h₁₆
      exact_mod_cast h₁₄
    have h₉ : r_nat % 2 = 1 := by
      have h₁₀ := Nat.Prime.eq_two_or_odd hr_prime
      cases h₁₀ with
      | inl h₁₀ =>
        exfalso
        linarith
      | inr h₁₀ =>
        exact h₁₀
    have h₁₀ : r_nat % 6 = 1 := by
      have h₁₁ : r_nat % 2 = 1 := h₉
      have h₁₂ : r_nat % 3 = 1 := by exact_mod_cast h₈
      omega
    have h₁₁ : 6 ∣ r_nat - 1 := by
      have h₁₂ : r_nat % 6 = 1 := h₁₀
      have h₁₃ : r_nat ≥ 1 := Nat.Prime.one_lt hr_prime |>.le
      omega
    -- Convert back to r.natAbs
    have h₁₂ : 6 ∣ (r.natAbs - 1) := by
      rw [h₅]
      exact h₁₁
    exact h₁₂
  have h₅ : (2 * lam + 1) ^ 2 + 3 = 4 * (lam ^ 2 + lam + 1) := lambda_identity lam
  exact ⟨h₃, h₄, h₅⟩