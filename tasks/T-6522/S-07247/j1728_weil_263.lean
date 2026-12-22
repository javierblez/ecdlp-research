import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
j = 1728 Weil-pairing facts for the inert prime 263.
The Gaussian endomorphism satisfies phi^2 = -1 and Rosati adjointness.
-/

lemma prime_263 : Nat.Prime 263 := by
  norm_num

instance : Fact (Nat.Prime 263) := ⟨prime_263⟩

/-- `-1` is not a square in `ZMod 263`, because `263 ≡ 3 mod 4`. -/
lemma neg_one_not_square_263 : ∀ x : ZMod 263, x ^ 2 ≠ -1 := by
  intro x hx
  have hmod : 263 % 4 = 3 := by norm_num
  have hiff := ZMod.exists_sq_eq_neg_one_iff (p := 263)
  have hs : IsSquare (-1 : ZMod 263) := ⟨x, by rw [← hx, pow_two]⟩
  exact (hiff.mp hs) hmod

/-- A sum of two squares vanishes in `ZMod 263` only when both summands vanish. -/
lemma sum_sq_eq_zero_263 (a b : ZMod 263) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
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
    exact (neg_one_not_square_263 (a * b⁻¹) hsq).elim


/-- `t^2 + 1` is never zero in `ZMod 263`. -/
lemma t_sq_add_one_ne_zero_263 : ∀ t : ZMod 263, t ^ 2 + 1 ≠ 0 := by
  intro t ht
  have : t ^ 2 = -1 := by
    have := eq_neg_of_add_eq_zero_left ht
    simpa using this
  exact neg_one_not_square_263 t this

/-- A nonzero pair in `(ZMod 263)^2` has nonzero Gaussian norm. -/
lemma norm_ne_zero_263 (a b : ZMod 263) (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro hz
  have hab := sum_sq_eq_zero_263 a b hz
  cases h with
  | inl ha => exact ha hab.1
  | inr hb => exact hb hab.2

/-- Phi-isometry, Verheul self-pairing, and the E[263] distortion criterion. -/
theorem j1728_weil_263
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
    (horder : ∀ k : ℤ, e P0 (phi P0) ^ k = 1 ↔ (263 : ℤ) ∣ k) :
    (∀ P Q, e (phi P) (phi Q) = e P Q) ∧
      (∀ a b : ℤ,
        e (a • P0 + b • phi P0) (phi (a • P0 + b • phi P0)) =
          e P0 (phi P0) ^ (a ^ 2 + b ^ 2)) ∧
      (∀ a b : ℤ,
        e (a • P0 + b • phi P0) (phi (a • P0 + b • phi P0)) = 1 ↔
          (263 : ℤ) ∣ a ∧ (263 : ℤ) ∣ b) := by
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
    have hdiv : (263 : ℤ) ∣ a ^ 2 + b ^ 2 := (horder (a ^ 2 + b ^ 2)).mp hpow
    have hz : ((a : ZMod 263) ^ 2 + (b : ZMod 263) ^ 2) = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 263) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 263).mpr hdiv
      simpa using hcast
    have hab := sum_sq_eq_zero_263 (a : ZMod 263) (b : ZMod 263) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 263).mp hab.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b 263).mp hab.2⟩
  · intro h
    rcases h with ⟨⟨a', ha⟩, ⟨b', hb⟩⟩
    have hsum : (263 : ℤ) ∣ a ^ 2 + b ^ 2 := by
      refine ⟨263 * a' ^ 2 + 263 * b' ^ 2, ?_⟩
      rw [ha, hb]
      ring
    have hpow : e P0 (phi P0) ^ (a ^ 2 + b ^ 2) = 1 := (horder _).mpr hsum
    rw [hverheul a b, hpow]
