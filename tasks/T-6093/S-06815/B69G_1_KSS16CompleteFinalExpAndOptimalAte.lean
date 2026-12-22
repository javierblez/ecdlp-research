import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace B69G_1

def rKSS16 (u : ℤ) : ℤ :=
  u ^ 8 + 48 * u ^ 4 + 625

def p980KSS16 (u : ℤ) : ℤ :=
  u ^ 10 + 2 * u ^ 9 + 5 * u ^ 8 + 48 * u ^ 6 + 152 * u ^ 5 + 240 * u ^ 4 + 625 * u ^ 2 + 2398 * u + 3125

/-- Universal `KSS16` (`k = 16, j = 1728, D = 1`) Complete `(p^16 - 1)/r_16` Final-Exponentiation,
    Optimal-Ate Short-Vector Congruence & Cyclotomic `G_{Φ_16}` Unitary Inversion Theorem. -/
theorem universal_kss16_complete_final_exp_and_optimal_ate (u : ℤ) :
    p980KSS16 u - (56 * u ^ 5 + 1148 * u) = (u ^ 2 + 2 * u + 5) * rKSS16 u ∧
    rKSS16 u ∣ (u ^ 3 * p980KSS16 u + 140 * (11 * u ^ 4 + 250)) ∧
    rKSS16 u ∣ (p980KSS16 u ^ 4 + 131766880000 * (u ^ 4 + 24)) ∧
    rKSS16 u ∣ (p980KSS16 u ^ 8 + 980 ^ 8) ∧
    (∀ p : ℤ, 980 * p = p980KSS16 u →
      rKSS16 u ∣ (980 ^ 8 * (p ^ 8 + 1)) ∧ rKSS16 u ∣ (980 ^ 8 * (p ^ 16 - 1))) ∧
    (∀ {G : Type*} [CommGroup G] (f : G) (p : ℤ),
      f ^ (p ^ 16 - 1) = 1 →
      (f ^ (p ^ 8 - 1)) ^ (p ^ 8) = (f ^ (p ^ 8 - 1))⁻¹ ∧
      (f ^ (p ^ 8 - 1)) ^ (p ^ 16) = f ^ (p ^ 8 - 1) ∧
      (f ^ (p ^ 8 - 1) = 1 → (f ^ (p ^ 8 - 1)) ^ (p ^ 8 + 1) = 1)) := by
  have hpmod : p980KSS16 u - (56 * u ^ 5 + 1148 * u) = (u ^ 2 + 2 * u + 5) * rKSS16 u := by
    unfold p980KSS16 rKSS16; ring
  have hate1 : rKSS16 u ∣ (u ^ 3 * p980KSS16 u + 140 * (11 * u ^ 4 + 250)) :=
    ⟨u ^ 5 + 2 * u ^ 4 + 5 * u ^ 3 + 56, by unfold p980KSS16 rKSS16; ring⟩
  have hsq_mod : rKSS16 u ∣ ((56 * u ^ 5 + 1148 * u) ^ 2 + 21952 * u ^ 6 + 642096 * u ^ 2) :=
    ⟨3136 * u ^ 2, by unfold rKSS16; ring⟩
  have hp_eq : p980KSS16 u = (56 * u ^ 5 + 1148 * u) + (u ^ 2 + 2 * u + 5) * rKSS16 u := by
    calc p980KSS16 u = (56 * u ^ 5 + 1148 * u) + (p980KSS16 u - (56 * u ^ 5 + 1148 * u)) := by ring
      _ = (56 * u ^ 5 + 1148 * u) + (u ^ 2 + 2 * u + 5) * rKSS16 u := by rw [hpmod]
  have hp2_mod : rKSS16 u ∣ (p980KSS16 u ^ 2 - (-21952 * u ^ 6 - 642096 * u ^ 2)) := by
    obtain ⟨ks, hks⟩ := hsq_mod
    rw [hp_eq]
    refine ⟨ks + 2 * (56 * u ^ 5 + 1148 * u) * (u ^ 2 + 2 * u + 5) +
            (u ^ 2 + 2 * u + 5) ^ 2 * rKSS16 u, ?_⟩
    calc ((56 * u ^ 5 + 1148 * u) + (u ^ 2 + 2 * u + 5) * rKSS16 u) ^ 2 -
            (-21952 * u ^ 6 - 642096 * u ^ 2)
        = ((56 * u ^ 5 + 1148 * u) ^ 2 + 21952 * u ^ 6 + 642096 * u ^ 2) +
          rKSS16 u * (2 * (56 * u ^ 5 + 1148 * u) * (u ^ 2 + 2 * u + 5) +
                      (u ^ 2 + 2 * u + 5) ^ 2 * rKSS16 u) := by ring
      _ = rKSS16 u * (ks + 2 * (56 * u ^ 5 + 1148 * u) * (u ^ 2 + 2 * u + 5) +
                      (u ^ 2 + 2 * u + 5) ^ 2 * rKSS16 u) := by rw [hks]; ring
  have hate4 : rKSS16 u ∣ (p980KSS16 u ^ 4 + 131766880000 * (u ^ 4 + 24)) := by
    obtain ⟨k2, hk2⟩ := hp2_mod
    have h4_base : (-21952 * u ^ 6 - 642096 * u ^ 2) ^ 2 + 131766880000 * (u ^ 4 + 24) =
        rKSS16 u * (481890304 * u ^ 4 + 5059848192) := by
      unfold rKSS16; ring
    have hp2_eq : p980KSS16 u ^ 2 = (-21952 * u ^ 6 - 642096 * u ^ 2) + rKSS16 u * k2 := by
      calc p980KSS16 u ^ 2 = (-21952 * u ^ 6 - 642096 * u ^ 2) +
              (p980KSS16 u ^ 2 - (-21952 * u ^ 6 - 642096 * u ^ 2)) := by ring
        _ = (-21952 * u ^ 6 - 642096 * u ^ 2) + rKSS16 u * k2 := by rw [hk2]
    refine ⟨(481890304 * u ^ 4 + 5059848192) +
            2 * (-21952 * u ^ 6 - 642096 * u ^ 2) * k2 + rKSS16 u * k2 ^ 2, ?_⟩
    calc p980KSS16 u ^ 4 + 131766880000 * (u ^ 4 + 24)
        = (p980KSS16 u ^ 2) ^ 2 + 131766880000 * (u ^ 4 + 24) := by ring
      _ = ((-21952 * u ^ 6 - 642096 * u ^ 2) + rKSS16 u * k2) ^ 2 + 131766880000 * (u ^ 4 + 24) := by rw [hp2_eq]
      _ = ((-21952 * u ^ 6 - 642096 * u ^ 2) ^ 2 + 131766880000 * (u ^ 4 + 24)) +
          rKSS16 u * (2 * (-21952 * u ^ 6 - 642096 * u ^ 2) * k2 + rKSS16 u * k2 ^ 2) := by ring
      _ = rKSS16 u * ((481890304 * u ^ 4 + 5059848192) +
          2 * (-21952 * u ^ 6 - 642096 * u ^ 2) * k2 + rKSS16 u * k2 ^ 2) := by rw [h4_base]; ring
  have hphi16 : rKSS16 u ∣ (p980KSS16 u ^ 8 + 980 ^ 8) := by
    obtain ⟨k4, hk4⟩ := hate4
    have h8_base : (-131766880000 * (u ^ 4 + 24)) ^ 2 + 980 ^ 8 =
        rKSS16 u * 17362510664934400000000 := by
      unfold rKSS16; ring
    have hp4_eq : p980KSS16 u ^ 4 = -131766880000 * (u ^ 4 + 24) + rKSS16 u * k4 := by
      calc p980KSS16 u ^ 4 = -131766880000 * (u ^ 4 + 24) +
              (p980KSS16 u ^ 4 + 131766880000 * (u ^ 4 + 24)) := by ring
        _ = -131766880000 * (u ^ 4 + 24) + rKSS16 u * k4 := by rw [hk4]
    refine ⟨17362510664934400000000 - 263533760000 * (u ^ 4 + 24) * k4 + rKSS16 u * k4 ^ 2, ?_⟩
    calc p980KSS16 u ^ 8 + 980 ^ 8
        = (p980KSS16 u ^ 4) ^ 2 + 980 ^ 8 := by ring
      _ = (-131766880000 * (u ^ 4 + 24) + rKSS16 u * k4) ^ 2 + 980 ^ 8 := by rw [hp4_eq]
      _ = ((-131766880000 * (u ^ 4 + 24)) ^ 2 + 980 ^ 8) +
          rKSS16 u * (-263533760000 * (u ^ 4 + 24) * k4 + rKSS16 u * k4 ^ 2) := by ring
      _ = rKSS16 u * (17362510664934400000000 - 263533760000 * (u ^ 4 + 24) * k4 + rKSS16 u * k4 ^ 2) := by
            rw [h8_base]; ring
  have hfinal : ∀ p : ℤ, 980 * p = p980KSS16 u →
      rKSS16 u ∣ (980 ^ 8 * (p ^ 8 + 1)) ∧ rKSS16 u ∣ (980 ^ 8 * (p ^ 16 - 1)) := by
    intro p hp
    have h1 : 980 ^ 8 * (p ^ 8 + 1) = p980KSS16 u ^ 8 + 980 ^ 8 := by
      rw [← hp]; ring
    have hdiv8 : rKSS16 u ∣ (980 ^ 8 * (p ^ 8 + 1)) := by rw [h1]; exact hphi16
    have hdiv16 : rKSS16 u ∣ (980 ^ 8 * (p ^ 16 - 1)) := by
      obtain ⟨k, hk⟩ := hdiv8
      exact ⟨k * (p ^ 8 - 1), by
        calc 980 ^ 8 * (p ^ 16 - 1) = (980 ^ 8 * (p ^ 8 + 1)) * (p ^ 8 - 1) := by ring
          _ = rKSS16 u * (k * (p ^ 8 - 1)) := by rw [hk]; ring⟩
    exact ⟨hdiv8, hdiv16⟩
  refine ⟨hpmod, hate1, hate4, hphi16, hfinal, ?_⟩
  intro G _ f p hf16
  have hunit : (f ^ (p ^ 8 - 1)) ^ (p ^ 8) = (f ^ (p ^ 8 - 1))⁻¹ := by
    have hprod : (f ^ (p ^ 8 - 1)) ^ (p ^ 8) * f ^ (p ^ 8 - 1) = 1 := by
      rw [← zpow_mul, ← zpow_add]
      have hexp : (p ^ 8 - 1) * p ^ 8 + (p ^ 8 - 1) = p ^ 16 - 1 := by ring
      rw [hexp, hf16]
    exact eq_inv_of_mul_eq_one_left hprod
  have hper : (f ^ (p ^ 8 - 1)) ^ (p ^ 16) = f ^ (p ^ 8 - 1) := by
    have hexp : p ^ 16 = p ^ 8 * p ^ 8 := by ring
    rw [hexp, zpow_mul, hunit, inv_zpow, hunit, inv_inv]
  refine ⟨hunit, hper, fun h1 => by rw [h1, one_zpow]⟩

end B69G_1
