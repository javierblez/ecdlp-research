import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace B68G_1

def rKSS8 (u : ℤ) : ℤ :=
  u ^ 4 - 8 * u ^ 2 + 25

def p180KSS8 (u : ℤ) : ℤ :=
  u ^ 6 + 2 * u ^ 5 - 3 * u ^ 4 + 8 * u ^ 3 - 15 * u ^ 2 - 82 * u + 125

/-- Universal `KSS8` (`k = 8, j = 1728, D = 1`) Complete `(p^8 - 1)/r_8` Final-Exponentiation,
    Optimal-Ate Short-Vector Congruence & Cyclotomic `G_{Φ_8}` Unitary Inversion Theorem. -/
theorem universal_kss8_complete_final_exp_and_optimal_ate (u : ℤ) :
    p180KSS8 u - (24 * u ^ 3 - 132 * u) = (u ^ 2 + 2 * u + 5) * rKSS8 u ∧
    rKSS8 u ∣ (3 * u * p180KSS8 u - 180 * (u ^ 2 - 10)) ∧
    rKSS8 u ∣ (p180KSS8 u ^ 2 + 10800 * (u ^ 2 - 4)) ∧
    rKSS8 u ∣ (p180KSS8 u ^ 4 + 180 ^ 4) ∧
    (∀ p : ℤ, 180 * p = p180KSS8 u →
      rKSS8 u ∣ (180 ^ 4 * (p ^ 4 + 1)) ∧ rKSS8 u ∣ (180 ^ 4 * (p ^ 8 - 1))) ∧
    (∀ {G : Type*} [CommGroup G] (f : G) (p : ℤ),
      f ^ (p ^ 8 - 1) = 1 →
      (f ^ (p ^ 4 - 1)) ^ (p ^ 4) = (f ^ (p ^ 4 - 1))⁻¹ ∧
      (f ^ (p ^ 4 - 1)) ^ (p ^ 8) = f ^ (p ^ 4 - 1) ∧
      (f ^ (p ^ 4 - 1) = 1 → (f ^ (p ^ 4 - 1)) ^ (p ^ 4 + 1) = 1)) := by
  have hpmod : p180KSS8 u - (24 * u ^ 3 - 132 * u) = (u ^ 2 + 2 * u + 5) * rKSS8 u := by
    unfold p180KSS8 rKSS8; ring
  have hate1 : rKSS8 u ∣ (3 * u * p180KSS8 u - 180 * (u ^ 2 - 10)) :=
    ⟨3 * u ^ 3 + 6 * u ^ 2 + 15 * u + 72, by unfold p180KSS8 rKSS8; ring⟩
  have hsq_mod : rKSS8 u ∣ ((24 * u ^ 3 - 132 * u) ^ 2 + 10800 * (u ^ 2 - 4)) :=
    ⟨576 * u ^ 2 - 1728, by unfold rKSS8; ring⟩
  have hp_eq : p180KSS8 u = (24 * u ^ 3 - 132 * u) + (u ^ 2 + 2 * u + 5) * rKSS8 u := by
    calc p180KSS8 u = (24 * u ^ 3 - 132 * u) + (p180KSS8 u - (24 * u ^ 3 - 132 * u)) := by ring
      _ = (24 * u ^ 3 - 132 * u) + (u ^ 2 + 2 * u + 5) * rKSS8 u := by rw [hpmod]
  have hate2 : rKSS8 u ∣ (p180KSS8 u ^ 2 + 10800 * (u ^ 2 - 4)) := by
    obtain ⟨ks, hks⟩ := hsq_mod
    rw [hp_eq]
    refine ⟨ks + 2 * (24 * u ^ 3 - 132 * u) * (u ^ 2 + 2 * u + 5) +
            (u ^ 2 + 2 * u + 5) ^ 2 * rKSS8 u, ?_⟩
    calc ((24 * u ^ 3 - 132 * u) + (u ^ 2 + 2 * u + 5) * rKSS8 u) ^ 2 + 10800 * (u ^ 2 - 4)
        = ((24 * u ^ 3 - 132 * u) ^ 2 + 10800 * (u ^ 2 - 4)) +
          rKSS8 u * (2 * (24 * u ^ 3 - 132 * u) * (u ^ 2 + 2 * u + 5) +
                     (u ^ 2 + 2 * u + 5) ^ 2 * rKSS8 u) := by ring
      _ = rKSS8 u * (ks + 2 * (24 * u ^ 3 - 132 * u) * (u ^ 2 + 2 * u + 5) +
                     (u ^ 2 + 2 * u + 5) ^ 2 * rKSS8 u) := by rw [hks]; ring
  have hphi8 : rKSS8 u ∣ (p180KSS8 u ^ 4 + 180 ^ 4) := by
    obtain ⟨k2, hk2⟩ := hate2
    have h4_base : (-10800 * (u ^ 2 - 4)) ^ 2 + 180 ^ 4 = rKSS8 u * 116640000 := by
      unfold rKSS8; ring
    have hp2_eq : p180KSS8 u ^ 2 = -10800 * (u ^ 2 - 4) + rKSS8 u * k2 := by
      calc p180KSS8 u ^ 2 = -10800 * (u ^ 2 - 4) + (p180KSS8 u ^ 2 + 10800 * (u ^ 2 - 4)) := by ring
        _ = -10800 * (u ^ 2 - 4) + rKSS8 u * k2 := by rw [hk2]
    refine ⟨116640000 - 21600 * (u ^ 2 - 4) * k2 + rKSS8 u * k2 ^ 2, ?_⟩
    calc p180KSS8 u ^ 4 + 180 ^ 4
        = (p180KSS8 u ^ 2) ^ 2 + 180 ^ 4 := by ring
      _ = (-10800 * (u ^ 2 - 4) + rKSS8 u * k2) ^ 2 + 180 ^ 4 := by rw [hp2_eq]
      _ = ((-10800 * (u ^ 2 - 4)) ^ 2 + 180 ^ 4) +
          rKSS8 u * (-21600 * (u ^ 2 - 4) * k2 + rKSS8 u * k2 ^ 2) := by ring
      _ = rKSS8 u * (116640000 - 21600 * (u ^ 2 - 4) * k2 + rKSS8 u * k2 ^ 2) := by
            rw [h4_base]; ring
  have hfinal : ∀ p : ℤ, 180 * p = p180KSS8 u →
      rKSS8 u ∣ (180 ^ 4 * (p ^ 4 + 1)) ∧ rKSS8 u ∣ (180 ^ 4 * (p ^ 8 - 1)) := by
    intro p hp
    have h1 : 180 ^ 4 * (p ^ 4 + 1) = p180KSS8 u ^ 4 + 180 ^ 4 := by
      rw [← hp]; ring
    have hdiv4 : rKSS8 u ∣ (180 ^ 4 * (p ^ 4 + 1)) := by rw [h1]; exact hphi8
    have hdiv8 : rKSS8 u ∣ (180 ^ 4 * (p ^ 8 - 1)) := by
      obtain ⟨k, hk⟩ := hdiv4
      exact ⟨k * (p ^ 4 - 1), by
        calc 180 ^ 4 * (p ^ 8 - 1) = (180 ^ 4 * (p ^ 4 + 1)) * (p ^ 4 - 1) := by ring
          _ = rKSS8 u * (k * (p ^ 4 - 1)) := by rw [hk]; ring⟩
    exact ⟨hdiv4, hdiv8⟩
  refine ⟨hpmod, hate1, hate2, hphi8, hfinal, ?_⟩
  intro G _ f p hf8
  have hunit : (f ^ (p ^ 4 - 1)) ^ (p ^ 4) = (f ^ (p ^ 4 - 1))⁻¹ := by
    have hprod : (f ^ (p ^ 4 - 1)) ^ (p ^ 4) * f ^ (p ^ 4 - 1) = 1 := by
      rw [← zpow_mul, ← zpow_add]
      have hexp : (p ^ 4 - 1) * p ^ 4 + (p ^ 4 - 1) = p ^ 8 - 1 := by ring
      rw [hexp, hf8]
    exact eq_inv_of_mul_eq_one_left hprod
  have hper : (f ^ (p ^ 4 - 1)) ^ (p ^ 8) = f ^ (p ^ 4 - 1) := by
    have hexp : p ^ 8 = p ^ 4 * p ^ 4 := by ring
    rw [hexp, zpow_mul, hunit, inv_zpow, hunit, inv_inv]
  refine ⟨hunit, hper, fun h1 => by rw [h1, one_zpow]⟩

end B68G_1
