import Mathlib.Tactic.Ring

namespace B10H_2

def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Exact mod-3 Eisenstein norm criterion: `eNorm a b = (a + b)^2 - 3*a*b`, so `3 ∣ eNorm a b`
    holds if and only if `3 ∣ (a + b)`. -/
theorem eNorm_div3_iff (a b : ℤ) : eNorm a b % 3 = 0 ↔ (a + b) % 3 = 0 := by
  set q := (a + b) / 3
  have hs : a + b = 3 * q ∨ a + b = 3 * q + 1 ∨ a + b = 3 * q + 2 := by omega
  have hid : eNorm a b = (a + b) ^ 2 - 3 * (a * b) := by unfold eNorm; ring
  rw [hid]
  rcases hs with h0 | h1 | h2
  · rw [h0]; have : (3 * q) ^ 2 - 3 * (a * b) = 3 * (3 * q ^ 2 - a * b) := by ring
    rw [this]; omega
  · rw [h1]; have : (3 * q + 1) ^ 2 - 3 * (a * b) = 3 * (3 * q ^ 2 + 2 * q - a * b) + 1 := by ring
    rw [this]; omega
  · rw [h2]; have : (3 * q + 2) ^ 2 - 3 * (a * b) = 3 * (3 * q ^ 2 + 4 * q + 1 - a * b) + 1 := by ring
    rw [this]; omega

private theorem eNorm_mod4_and_odd (a b : ℤ) :
    (eNorm a b % 4 = 0 ↔ a % 2 = 0 ∧ b % 2 = 0) ∧
    (eNorm a b % 2 = 1 ↔ ¬ (a % 2 = 0 ∧ b % 2 = 0)) := by
  unfold eNorm
  set qa := a / 2; set qb := b / 2
  have ha : a = 2 * qa ∨ a = 2 * qa + 1 := by omega
  have hb : b = 2 * qb ∨ b = 2 * qb + 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · have h : (2 * qa) ^ 2 - 2 * qa * (2 * qb) + (2 * qb) ^ 2 =
        4 * (qa ^ 2 - qa * qb + qb ^ 2) := by ring
    rw [h]; omega
  · have h : (2 * qa) ^ 2 - 2 * qa * (2 * qb + 1) + (2 * qb + 1) ^ 2 =
        2 * (2 * qa ^ 2 - 2 * qa * qb - qa + 2 * qb ^ 2 + 2 * qb) + 1 := by ring
    rw [h]; omega
  · have h : (2 * qa + 1) ^ 2 - (2 * qa + 1) * (2 * qb) + (2 * qb) ^ 2 =
        2 * (2 * qa ^ 2 + 2 * qa - 2 * qa * qb - qb + 2 * qb ^ 2) + 1 := by ring
    rw [h]; omega
  · have h : (2 * qa + 1) ^ 2 - (2 * qa + 1) * (2 * qb + 1) + (2 * qb + 1) ^ 2 =
        2 * (2 * qa ^ 2 + qa - 2 * qa * qb + qb + 2 * qb ^ 2) + 1 := by ring
    rw [h]; omega

/-- Complete `(mod 12)` sextic-twist classification for EVERY odd ordinary `j = 0` prime
    `p = eNorm c d ≡ 1 (mod 3)`: among the 6 sextic twists, EXACTLY 3 have `3 ∣ #E`,
    EXACTLY 1 has `12 ∣ #E`, and EXACTLY 2 have `gcd(#E, 6) = 1` (the sole prime-order candidates). -/
theorem j0_six_twists_complete_mod12 (c d : ℤ)
    (hp2 : eNorm c d % 2 = 1) (hp3 : eNorm c d % 3 = 1) :
    let orders : List ℤ :=
      [eNorm (c - 1) d, eNorm (c + 1) d,
       eNorm c (d - 1), eNorm c (d + 1),
       eNorm (c - 1) (d - 1), eNorm (c + 1) (d + 1)]
    (orders.filter (fun o => decide (o % 3 = 0))).length = 3 ∧
    (orders.filter (fun o => decide (o % 12 = 0))).length = 1 ∧
    (orders.filter (fun o => decide (o % 2 = 1 ∧ o % 3 ≠ 0))).length = 2 := by
  have hsne0 : (c + d) % 3 ≠ 0 := by
    intro h0; have := (eNorm_div3_iff c d).mpr h0; omega
  have h12_iff : ∀ o : ℤ, o % 12 = 0 ↔ (o % 4 = 0 ∧ o % 3 = 0) := by intro o; omega
  have hmod4 := fun a b => (eNorm_mod4_and_odd a b).1
  have hodd := fun a b => (eNorm_mod4_and_odd a b).2
  have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
  have hnot00 : ¬ (c % 2 = 0 ∧ d % 2 = 0) := (hodd c d).mp hp2
  have hs12 : (c + d) % 3 = 1 ∨ (c + d) % 3 = 2 := by omega
  dsimp only
  simp only [List.filter, decide_eq_true_eq, h12_iff, hmod4, hodd, eNorm_div3_iff]
  rcases hc2 with hc0 | hc1 <;> rcases hd2 with hd0 | hd1
  · exact absurd ⟨hc0, hd0⟩ hnot00
  · rcases hs12 with hs | hs <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      simp [eNorm_div3_iff, hc0, hd1, show (c - 1) % 2 = 1 by omega, show (c + 1) % 2 = 1 by omega,
            show (d - 1) % 2 = 0 by omega, show (d + 1) % 2 = 0 by omega,
            show (c - 1 + d) % 3 = 0 ↔ (c + d) % 3 = 1 by omega,
            show (c + 1 + d) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c + (d - 1)) % 3 = 0 ↔ (c + d) % 3 = 1 by omega,
            show (c + (d + 1)) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c - 1 + (d - 1)) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c + 1 + (d + 1)) % 3 = 0 ↔ (c + d) % 3 = 1 by omega, hs]
  · rcases hs12 with hs | hs <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      simp [eNorm_div3_iff, hc1, hd0, show (c - 1) % 2 = 0 by omega, show (c + 1) % 2 = 0 by omega,
            show (d - 1) % 2 = 1 by omega, show (d + 1) % 2 = 1 by omega,
            show (c - 1 + d) % 3 = 0 ↔ (c + d) % 3 = 1 by omega,
            show (c + 1 + d) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c + (d - 1)) % 3 = 0 ↔ (c + d) % 3 = 1 by omega,
            show (c + (d + 1)) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c - 1 + (d - 1)) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c + 1 + (d + 1)) % 3 = 0 ↔ (c + d) % 3 = 1 by omega, hs]
  · rcases hs12 with hs | hs <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      simp [eNorm_div3_iff, hc1, hd1, show (c - 1) % 2 = 0 by omega, show (c + 1) % 2 = 0 by omega,
            show (d - 1) % 2 = 0 by omega, show (d + 1) % 2 = 0 by omega,
            show (c - 1 + d) % 3 = 0 ↔ (c + d) % 3 = 1 by omega,
            show (c + 1 + d) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c + (d - 1)) % 3 = 0 ↔ (c + d) % 3 = 1 by omega,
            show (c + (d + 1)) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c - 1 + (d - 1)) % 3 = 0 ↔ (c + d) % 3 = 2 by omega,
            show (c + 1 + (d + 1)) % 3 = 0 ↔ (c + d) % 3 = 1 by omega, hs]

end B10H_2
