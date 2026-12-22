import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
j = 1728 Weil-pairing facts for the inert prime 223.
The Gaussian endomorphism satisfies phi^2 = -1 and Rosati adjointness.
-/

lemma prime_223 : Nat.Prime 223 := by
  norm_num

instance : Fact (Nat.Prime 223) := ⟨prime_223⟩

/-- `-1` is not a square in `ZMod 223`, because `223 ≡ 3 mod 4`. -/
lemma neg_one_not_square_223 : ∀ x : ZMod 223, x ^ 2 ≠ -1 := by
  intro x hx
  have hmod : 223 % 4 = 3 := by norm_num
  have hiff := ZMod.exists_sq_eq_neg_one_iff (p := 223)
  have hs : IsSquare (-1 : ZMod 223) := ⟨x, by rw [← hx, pow_two]⟩
  exact (hiff.mp hs) hmod

/-- A sum of two squares vanishes in `ZMod 223` only when both summands vanish. -/
lemma sum_sq_eq_zero_223 (a b : ZMod 223) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ^ 2 = 0 := by simpa using h
    exact ⟨eq_zero_of_pow_eq_zero ha, rfl⟩
  · have hsq : (a * b⁻¹) ^ 2 = -1 := by
      have : a ^ 2 = -b ^ 2 := eq_neg_of_add_eq_zero_left h
      calc
        (a * b⁻¹) ^ 2 = a ^ 2 * (b⁻¹) ^ 2 := by ring
        _ = (-b ^ 2) * (b⁻¹) ^ 2 := by rw [this]
        _ = -((b * b⁻¹) ^ 2) := by ring
        _ = -1 := by simp [mul_inv_cancel₀ hb]
    exact (neg_one_not_square_223 (a * b⁻¹) hsq).elim

/-- Phi-isometry, Verheul self-pairing, and the E[223] distortion criterion. -/
theorem j1728_weil_223
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (e : G → G → M) (phi : G → G)
    (he_add_left : ∀ P P' Q, e (P + P') Q = e P Q * e P' Q)
    (he_add_right : ∀ P Q Q', e P (Q + Q') = e P Q * e P Q')
    (he_zsmul_left : ∀ (n : ℤ) P Q, e (n • P) Q = e P Q ^ n)
    (he_zsmul_right : ∀ (n : ℤ) P Q, e P (n • Q) = e P Q ^ n)
    (he_alt : ∀ P, e P P = 1)
    (hphi_add : ∀ P Q, phi (P + Q) = phi P + phi Q)
    (hphi_smul : ∀ (n : ℤ) P, phi (n • P) = n • phi P)
    (hphi_sq : ∀ P, phi (phi P) = -P)
    (hrosati : ∀ P Q, e (phi P) Q = e P (-phi Q))
    (P0 : G)
    (horder : ∀ k : ℤ, e P0 (phi P0) ^ k = 1 ↔ (223 : ℤ) ∣ k) :
    (∀ P Q, e (phi P) (phi Q) = e P Q) ∧
      (∀ a b : ℤ,
        e (a • P0 + b • phi P0) (phi (a • P0 + b • phi P0)) =
          e P0 (phi P0) ^ (a ^ 2 + b ^ 2)) ∧
      (∀ a b : ℤ,
        e (a • P0 + b • phi P0) (phi (a • P0 + b • phi P0)) = 1 ↔
          (223 : ℤ) ∣ a ∧ (223 : ℤ) ∣ b) := by
  have he_neg_right : ∀ P Q, e P (-Q) = (e P Q)⁻¹ := by
    intro P Q
    simpa using he_zsmul_right (-1) P Q
  have hiso : ∀ P Q, e (phi P) (phi Q) = e P Q := by
    intro P Q
    calc
      e (phi P) (phi Q) = e P (-phi (phi Q)) := hrosati P (phi Q)
      _ = e P (-(-Q)) := by rw [hphi_sq]
      _ = e P Q := by simp
  have hswap : e (phi P0) P0 = (e P0 (phi P0))⁻¹ := by
    calc
      e (phi P0) P0 = e P0 (-phi P0) := hrosati P0 P0
      _ = (e P0 (phi P0))⁻¹ := he_neg_right P0 (phi P0)
  have hverheul : ∀ a b : ℤ,
      e (a • P0 + b • phi P0) (phi (a • P0 + b • phi P0)) =
        e P0 (phi P0) ^ (a ^ 2 + b ^ 2) := by
    intro a b
    have hphiP : phi (a • P0 + b • phi P0) = a • phi P0 + -(b • P0) := by
      rw [hphi_add, hphi_smul, hphi_smul, hphi_sq]
      simp
    have hAA : e (a • P0) (a • phi P0) = e P0 (phi P0) ^ (a * a) := by
      rw [he_zsmul_left, he_zsmul_right, ← zpow_mul]
    have hAB : e (a • P0) (b • P0) = 1 := by
      rw [he_zsmul_left, he_zsmul_right, he_alt P0]
      simp
    have hBA : e (b • phi P0) (a • phi P0) = 1 := by
      rw [he_zsmul_left, he_zsmul_right, he_alt (phi P0)]
      simp
    have hBB : e (b • phi P0) (b • P0) = e P0 (phi P0) ^ (-(b * b)) := by
      rw [he_zsmul_left, he_zsmul_right, hswap, inv_zpow, inv_zpow, ← zpow_mul, ← zpow_neg]
    calc
      e (a • P0 + b • phi P0) (phi (a • P0 + b • phi P0))
          = e (a • P0 + b • phi P0) (a • phi P0 + -(b • P0)) := by rw [hphiP]
      _ = e (a • P0) (a • phi P0 + -(b • P0)) *
            e (b • phi P0) (a • phi P0 + -(b • P0)) := he_add_left _ _ _
      _ = (e (a • P0) (a • phi P0) * e (a • P0) (-(b • P0))) *
            (e (b • phi P0) (a • phi P0) * e (b • phi P0) (-(b • P0))) := by
            rw [he_add_right, he_add_right]
      _ = (e (a • P0) (a • phi P0) * (e (a • P0) (b • P0))⁻¹) *
            (e (b • phi P0) (a • phi P0) * (e (b • phi P0) (b • P0))⁻¹) := by
            rw [he_neg_right, he_neg_right]
      _ = (e P0 (phi P0) ^ (a * a) * (1 : M)⁻¹) *
            ((1 : M) * (e P0 (phi P0) ^ (-(b * b)))⁻¹) := by
            rw [hAA, hAB, hBA, hBB]
      _ = e P0 (phi P0) ^ (a * a) * e P0 (phi P0) ^ (b * b) := by
            simp
      _ = e P0 (phi P0) ^ (a * a + b * b) := by rw [← zpow_add]
      _ = e P0 (phi P0) ^ (a ^ 2 + b ^ 2) := by ring_nf
  refine ⟨hiso, hverheul, ?_⟩
  intro a b
  constructor
  · intro h
    have hpow : e P0 (phi P0) ^ (a ^ 2 + b ^ 2) = 1 := by
      rw [← hverheul a b, h]
    have hdiv : (223 : ℤ) ∣ a ^ 2 + b ^ 2 := (horder (a ^ 2 + b ^ 2)).mp hpow
    have hz : ((a : ZMod 223) ^ 2 + (b : ZMod 223) ^ 2) = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 223) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 223).mpr hdiv
      simpa using hcast
    have hab := sum_sq_eq_zero_223 (a : ZMod 223) (b : ZMod 223) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 223).mp hab.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b 223).mp hab.2⟩
  · intro h
    rcases h with ⟨⟨a', ha⟩, ⟨b', hb⟩⟩
    have hsum : (223 : ℤ) ∣ a ^ 2 + b ^ 2 := by
      refine ⟨223 * a' ^ 2 + 223 * b' ^ 2, ?_⟩
      rw [ha, hb]
      ring
    have hpow : e P0 (phi P0) ^ (a ^ 2 + b ^ 2) = 1 := (horder _).mpr hsum
    rw [hverheul a b, hpow]
