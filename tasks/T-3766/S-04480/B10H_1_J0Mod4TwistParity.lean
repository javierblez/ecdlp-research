import Mathlib.Tactic.Ring

namespace B10H_1

/-- Eisenstein norm `N(a + b*ω) = a^2 - a*b + b^2`. -/
def eNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Universal `j = 0` mod-4 obstruction: an Eisenstein norm `a^2 - a*b + b^2` is even if and only
    if BOTH `a` and `b` are even, which immediately forces `4 ∣ N(a, b)`. Hence NO ordinary `j = 0`
    curve over an odd prime `p ≡ 1 (mod 3)` can ever have `#E(F_p) ≡ 2 (mod 4)`. -/
theorem eNorm_even_iff_div4 (a b : ℤ) :
    (eNorm a b % 2 = 0 ↔ a % 2 = 0 ∧ b % 2 = 0) ∧
    (eNorm a b % 2 = 0 → eNorm a b % 4 = 0) := by
  unfold eNorm
  set qa := a / 2
  set qb := b / 2
  have ha : a = 2 * qa ∨ a = 2 * qa + 1 := by omega
  have hb : b = 2 * qb ∨ b = 2 * qb + 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · have h4 : (2 * qa) ^ 2 - 2 * qa * (2 * qb) + (2 * qb) ^ 2 =
        4 * (qa ^ 2 - qa * qb + qb ^ 2) := by ring
    rw [h4]; omega
  · have h1 : (2 * qa) ^ 2 - 2 * qa * (2 * qb + 1) + (2 * qb + 1) ^ 2 =
        2 * (2 * qa ^ 2 - 2 * qa * qb - qa + 2 * qb ^ 2 + 2 * qb) + 1 := by ring
    rw [h1]; omega
  · have h1 : (2 * qa + 1) ^ 2 - (2 * qa + 1) * (2 * qb) + (2 * qb) ^ 2 =
        2 * (2 * qa ^ 2 + 2 * qa - 2 * qa * qb - qb + 2 * qb ^ 2) + 1 := by ring
    rw [h1]; omega
  · have h1 : (2 * qa + 1) ^ 2 - (2 * qa + 1) * (2 * qb + 1) + (2 * qb + 1) ^ 2 =
        2 * (2 * qa ^ 2 + qa - 2 * qa * qb + qb + 2 * qb ^ 2) + 1 := by ring
    rw [h1]; omega

/-- Exact 2-of-6 mod-4 twist count: for EVERY odd `p = eNorm c d`, the 6 sextic twist orders
    split into exactly 2 orders divisible by 4 and 4 odd orders. -/
theorem j0_six_twists_exact_two_div4 (c d : ℤ) (hp : eNorm c d % 2 = 1) :
    let orders : List ℤ :=
      [eNorm (c - 1) d, eNorm (c + 1) d,
       eNorm c (d - 1), eNorm c (d + 1),
       eNorm (c - 1) (d - 1), eNorm (c + 1) (d + 1)]
    (orders.filter (fun o => decide (o % 4 = 0))).length = 2 ∧
    (orders.filter (fun o => decide (o % 2 = 1))).length = 4 := by
  have hc := Int.emod_two_eq_zero_or_one c
  have hd := Int.emod_two_eq_zero_or_one d
  have hnot00 : ¬ (c % 2 = 0 ∧ d % 2 = 0) := by
    intro h00
    have hev := (eNorm_even_iff_div4 c d).1.mpr h00
    omega
  have hmod4 : ∀ a b : ℤ, a % 2 = 0 → b % 2 = 0 → eNorm a b % 4 = 0 :=
    fun a b ha hb => (eNorm_even_iff_div4 a b).2 ((eNorm_even_iff_div4 a b).1.mpr ⟨ha, hb⟩)
  have hodd : ∀ a b : ℤ, ¬ (a % 2 = 0 ∧ b % 2 = 0) → eNorm a b % 2 = 1 := by
    intro a b hne
    have hne0 : eNorm a b % 2 ≠ 0 := fun h0 => hne ((eNorm_even_iff_div4 a b).1.mp h0)
    have h01 := Int.emod_two_eq_zero_or_one (eNorm a b)
    omega
  have hne4_of_odd : ∀ o : ℤ, o % 2 = 1 → o % 4 ≠ 0 := by intro o ho; omega
  dsimp only
  rcases hc with hc0 | hc1 <;> rcases hd with hd0 | hd1
  · exact absurd ⟨hc0, hd0⟩ hnot00
  · have o1 : eNorm (c - 1) d % 2 = 1 := hodd _ _ (by omega)
    have o2 : eNorm (c + 1) d % 2 = 1 := hodd _ _ (by omega)
    have o3 : eNorm c (d - 1) % 4 = 0 := hmod4 _ _ (by omega) (by omega)
    have o4 : eNorm c (d + 1) % 4 = 0 := hmod4 _ _ (by omega) (by omega)
    have o5 : eNorm (c - 1) (d - 1) % 2 = 1 := hodd _ _ (by omega)
    have o6 : eNorm (c + 1) (d + 1) % 2 = 1 := hodd _ _ (by omega)
    simp [List.filter, o1, o2, o3, o4, o5, o6,
      hne4_of_odd _ o1, hne4_of_odd _ o2, hne4_of_odd _ o5, hne4_of_odd _ o6,
      decide_eq_false (by omega : ¬ (eNorm c (d - 1) % 2 = 1)),
      decide_eq_false (by omega : ¬ (eNorm c (d + 1) % 2 = 1))]
  · have o1 : eNorm (c - 1) d % 4 = 0 := hmod4 _ _ (by omega) (by omega)
    have o2 : eNorm (c + 1) d % 4 = 0 := hmod4 _ _ (by omega) (by omega)
    have o3 : eNorm c (d - 1) % 2 = 1 := hodd _ _ (by omega)
    have o4 : eNorm c (d + 1) % 2 = 1 := hodd _ _ (by omega)
    have o5 : eNorm (c - 1) (d - 1) % 2 = 1 := hodd _ _ (by omega)
    have o6 : eNorm (c + 1) (d + 1) % 2 = 1 := hodd _ _ (by omega)
    simp [List.filter, o1, o2, o3, o4, o5, o6,
      hne4_of_odd _ o3, hne4_of_odd _ o4, hne4_of_odd _ o5, hne4_of_odd _ o6,
      decide_eq_false (by omega : ¬ (eNorm (c - 1) d % 2 = 1)),
      decide_eq_false (by omega : ¬ (eNorm (c + 1) d % 2 = 1))]
  · have o1 : eNorm (c - 1) d % 2 = 1 := hodd _ _ (by omega)
    have o2 : eNorm (c + 1) d % 2 = 1 := hodd _ _ (by omega)
    have o3 : eNorm c (d - 1) % 2 = 1 := hodd _ _ (by omega)
    have o4 : eNorm c (d + 1) % 2 = 1 := hodd _ _ (by omega)
    have o5 : eNorm (c - 1) (d - 1) % 4 = 0 := hmod4 _ _ (by omega) (by omega)
    have o6 : eNorm (c + 1) (d + 1) % 4 = 0 := hmod4 _ _ (by omega) (by omega)
    simp [List.filter, o1, o2, o3, o4, o5, o6,
      hne4_of_odd _ o1, hne4_of_odd _ o2, hne4_of_odd _ o3, hne4_of_odd _ o4,
      decide_eq_false (by omega : ¬ (eNorm (c - 1) (d - 1) % 2 = 1)),
      decide_eq_false (by omega : ¬ (eNorm (c + 1) (d + 1) % 2 = 1))]

end B10H_1
