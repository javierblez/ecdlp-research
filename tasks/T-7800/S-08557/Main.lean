import Mathlib

open WeierstrassCurve.Affine Polynomial

namespace ECDLP.R985

noncomputable def shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

@[simp] lemma shortCurve_a1 {R : Type*} [CommRing R] (a b : R) : (shortCurve a b).a₁ = 0 := rfl
@[simp] lemma shortCurve_a2 {R : Type*} [CommRing R] (a b : R) : (shortCurve a b).a₂ = 0 := rfl
@[simp] lemma shortCurve_a3 {R : Type*} [CommRing R] (a b : R) : (shortCurve a b).a₃ = 0 := rfl
@[simp] lemma shortCurve_a4 {R : Type*} [CommRing R] (a b : R) : (shortCurve a b).a₄ = a := rfl
@[simp] lemma shortCurve_a6 {R : Type*} [CommRing R] (a b : R) : (shortCurve a b).a₆ = b := rfl

lemma shortCurve_equation {R : Type*} [CommRing R] (a b x y : R) :
    (shortCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortCurve]

lemma shortCurve_discriminant {R : Type*} [CommRing R] (a b : R) :
    (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

noncomputable instance pointFintype (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve.Affine (ZMod p)) : Fintype W.Point := by
  classical
  exact Fintype.ofEquiv (Option {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2})
    W.nonsingularPointEquiv.symm

lemma zmod_two_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hpge : 2 ≤ p := hp.out.two_le
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  exact hp2 (le_antisymm hle hpge)

lemma zmod_sixteen_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (16 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp2
  have hpow : (16 : ZMod p) = 2 ^ 4 := by norm_num
  rw [hpow]
  exact pow_ne_zero 4 h2

lemma zmod_four_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp2
  have hpow : (4 : ZMod p) = 2 ^ 2 := by norm_num
  rw [hpow]
  exact pow_ne_zero 2 h2

lemma zmod_three_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 : 2 ≤ p := hp.out.two_le
  interval_cases p
  · norm_num at hdvd
  · exact hp3 rfl

lemma ls_val_eq_qc (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    legendreSym p (z.val : ℤ) = quadraticChar (ZMod p) z := by
  simp [legendreSym]

lemma fiber_card_int (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    (Fintype.card {y : ZMod p // y ^ 2 = a} : ℤ) = legendreSym p (a.val : ℤ) + 1 := by
  classical
  have h := legendreSym.card_sqrts (p := p) hp2 (a.val : ℤ)
  have hcast : (((a.val : ℤ) : ZMod p)) = a := by simp
  rw [hcast] at h
  have hset : {x : ZMod p | x ^ 2 = a}.toFinset = Finset.univ.filter (fun y : ZMod p => y ^ 2 = a) := by
    ext y; simp
  rw [hset] at h
  have hcard : Fintype.card {y : ZMod p // y ^ 2 = a} =
      (Finset.univ.filter (fun y : ZMod p => y ^ 2 = a)).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  exact h

/-- Part (1): Legendre-symbol point-count formula on Mathlib
`WeierstrassCurve.Affine.Point` over `ZMod p`. -/
theorem legendre_point_count {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a b : ZMod p) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ((Fintype.card (shortCurve a b).Point : ℤ) =
      (p : ℤ) + 1 +
        ∑ x : ZMod p, legendreSym p (((x ^ 3 + a * x + b).val : ℤ))) := by
  classical
  set E := shortCurve a b
  have hΔ : E.Δ ≠ 0 := by
    change (shortCurve a b).Δ ≠ 0
    rw [shortCurve_discriminant]
    exact mul_ne_zero (neg_ne_zero.mpr (zmod_sixteen_ne_zero p hp2)) hdisc
  have hEqN : ∀ x y, E.Nonsingular x y ↔ E.Equation x y := fun x y =>
    (E.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm
  let eN : {xy : ZMod p × ZMod p // E.Nonsingular xy.1 xy.2} ≃
      {xy : ZMod p × ZMod p // E.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => hEqN xy.1 xy.2)
  let ePt : E.Point ≃ Option {xy : ZMod p × ZMod p // E.Equation xy.1 xy.2} :=
    E.nonsingularPointEquiv.trans (Equiv.optionCongr eN)
  have hcardPt : Fintype.card E.Point =
      Fintype.card {xy : ZMod p × ZMod p // E.Equation xy.1 xy.2} + 1 := by
    rw [Fintype.card_congr ePt]
    exact Fintype.card_option
  let eSigma : {xy : ZMod p × ZMod p // E.Equation xy.1 xy.2} ≃
      Σ x : ZMod p, {y : ZMod p // E.Equation x y} :=
    { toFun := fun P => ⟨P.1.1, ⟨P.1.2, P.2⟩⟩
      invFun := fun S => ⟨(S.1, S.2.1), S.2.2⟩
      left_inv := fun P => rfl
      right_inv := fun S => by cases S; rfl }
  have hcardSigma : Fintype.card {xy : ZMod p × ZMod p // E.Equation xy.1 xy.2} =
      ∑ x : ZMod p, Fintype.card {y : ZMod p // E.Equation x y} := by
    rw [Fintype.card_congr eSigma, Fintype.card_sigma]
  have hfiber : ∀ x : ZMod p,
      (Fintype.card {y : ZMod p // E.Equation x y} : ℤ) =
        legendreSym p (((x ^ 3 + a * x + b).val : ℤ)) + 1 := by
    intro x
    have e : {y : ZMod p // E.Equation x y} ≃ {y : ZMod p // y ^ 2 = x ^ 3 + a * x + b} :=
      Equiv.subtypeEquivRight (fun y => shortCurve_equation a b x y)
    rw [Fintype.card_congr e]
    exact fiber_card_int (p := p) hp2 (x ^ 3 + a * x + b)
  have hcardNat : Fintype.card E.Point =
      (∑ x : ZMod p, Fintype.card {y : ZMod p // E.Equation x y}) + 1 := by
    rw [hcardPt, hcardSigma]
  have hsum_int : (((∑ x : ZMod p, Fintype.card {y : ZMod p // E.Equation x y}) : ℕ) : ℤ) =
      ∑ x : ZMod p, (legendreSym p (((x ^ 3 + a * x + b).val : ℤ)) + 1) := by
    push_cast
    exact Finset.sum_congr rfl (fun x _ => hfiber x)
  calc
    ((Fintype.card E.Point : ℕ) : ℤ)
        = ((((∑ x : ZMod p, Fintype.card {y : ZMod p // E.Equation x y}) + 1 : ℕ)) : ℤ) := by
            rw [hcardNat]
    _ = (((∑ x : ZMod p, Fintype.card {y : ZMod p // E.Equation x y}) : ℕ) : ℤ) + 1 := by
            push_cast; ring
    _ = (∑ x : ZMod p, (legendreSym p (((x ^ 3 + a * x + b).val : ℤ)) + 1)) + 1 := by
            rw [hsum_int]
    _ = (∑ x : ZMod p, legendreSym p (((x ^ 3 + a * x + b).val : ℤ))) +
          (∑ x : ZMod p, (1 : ℤ)) + 1 := by
            rw [Finset.sum_add_distrib]
    _ = (∑ x : ZMod p, legendreSym p (((x ^ 3 + a * x + b).val : ℤ))) + (p : ℤ) + 1 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card]
            simp
    _ = (p : ℤ) + 1 + ∑ x : ZMod p, legendreSym p (((x ^ 3 + a * x + b).val : ℤ)) := by
            ring

-- Part (2): twist lemmas
lemma twist_discriminant {R : Type*} [CommRing R] (a b d : R) :
    (shortCurve (d ^ 2 * a) (d ^ 3 * b)).Δ = d ^ 6 * (shortCurve a b).Δ := by
  rw [shortCurve_discriminant, shortCurve_discriminant]
  ring

lemma twist_discriminant_ne_zero_iff (p : ℕ) [Fact p.Prime] {a b d : ZMod p}
    (hd : ¬ IsSquare d) :
    (shortCurve (d ^ 2 * a) (d ^ 3 * b)).Δ ≠ 0 ↔ (shortCurve a b).Δ ≠ 0 := by
  have hd0 : d ≠ 0 := by
    intro h
    apply hd
    rw [h]
    exact ⟨0, by simp⟩
  have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd0
  rw [twist_discriminant]
  constructor
  · intro h hE
    apply h
    rw [hE, mul_zero]
  · intro h hTw
    exact (mul_ne_zero hd6 h) hTw

lemma twist_poly_ne_zero_iff (p : ℕ) [Fact p.Prime] {a b d : ZMod p}
    (hd : ¬ IsSquare d) :
    (4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 ≠ 0) ↔
      (4 * a ^ 3 + 27 * b ^ 2 ≠ 0) := by
  have hd0 : d ≠ 0 := by
    intro h
    apply hd
    rw [h]
    exact ⟨0, by simp⟩
  have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd0
  have hrel : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 =
      d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  rw [hrel]
  constructor
  · intro h hE
    apply h
    rw [hE, mul_zero]
  · intro h hTw
    exact (mul_ne_zero hd6 h) hTw

lemma twist_sum_legendre_zero (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2)
    (a b d : ZMod p) (hd : ¬ IsSquare d) :
    (∑ x : ZMod p, legendreSym p (((x ^ 3 + (d ^ 2 * a) * x + (d ^ 3 * b)).val : ℤ))) =
      - (∑ x : ZMod p, legendreSym p (((x ^ 3 + a * x + b).val : ℤ))) := by
  classical
  have hd0 : d ≠ 0 := by
    intro h
    apply hd
    rw [h]
    exact ⟨0, by simp⟩
  have hχd : quadraticChar (ZMod p) d = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr hd
  have hχd3 : quadraticChar (ZMod p) (d ^ 3) = -1 := by
    rw [show d ^ 3 = d ^ 3 by rfl, map_pow, hχd]
    norm_num
  let rhs0 : ZMod p → ZMod p := fun t => t ^ 3 + a * t + b
  let rhsD : ZMod p → ZMod p := fun x => x ^ 3 + (d ^ 2 * a) * x + (d ^ 3 * b)
  have hleft : (∑ x : ZMod p, legendreSym p ((rhsD x).val : ℤ)) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (rhsD x) := by
    exact Finset.sum_congr rfl (fun x _ => ls_val_eq_qc p (rhsD x))
  have hright : (∑ x : ZMod p, legendreSym p ((rhs0 x).val : ℤ)) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (rhs0 x) := by
    exact Finset.sum_congr rfl (fun x _ => ls_val_eq_qc p (rhs0 x))
  change (∑ x : ZMod p, legendreSym p ((rhsD x).val : ℤ)) =
      - (∑ x : ZMod p, legendreSym p ((rhs0 x).val : ℤ))
  rw [hleft, hright]
  have hreindex : (∑ t : ZMod p, quadraticChar (ZMod p) (rhsD (d * t))) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (rhsD x) := by
    refine Finset.sum_bij (fun t _ => d * t) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro t1 _ t2 _ h
      exact mul_left_cancel₀ hd0 h
    · intro x _
      refine ⟨d⁻¹ * x, Finset.mem_univ _, ?_⟩
      field_simp [hd0]
    · intro t _; rfl
  rw [← hreindex]
  calc
    (∑ t : ZMod p, quadraticChar (ZMod p) (rhsD (d * t)))
        = ∑ t : ZMod p, quadraticChar (ZMod p) (d ^ 3 * rhs0 t) := by
            apply Finset.sum_congr rfl
            intro t _
            congr 1
            simp [rhsD, rhs0]
            ring
    _ = ∑ t : ZMod p, quadraticChar (ZMod p) (d ^ 3) *
          quadraticChar (ZMod p) (rhs0 t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [map_mul]
    _ = ∑ t : ZMod p, (-1 : ℤ) * quadraticChar (ZMod p) (rhs0 t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [hχd3]
    _ = - (∑ t : ZMod p, quadraticChar (ZMod p) (rhs0 t)) := by
            rw [← Finset.mul_sum]; ring

theorem twist_point_count_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a b d : ZMod p) (hd : ¬ IsSquare d)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Fintype.card (shortCurve a b).Point +
        Fintype.card (shortCurve (d ^ 2 * a) (d ^ 3 * b)).Point = 2 * (p + 1) := by
  have hEdisc : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 ≠ 0 :=
    (twist_poly_ne_zero_iff (p := p) hd).mpr hdisc
  have hEcard := legendre_point_count (p := p) hp2 a b hdisc
  have hEdcard := legendre_point_count (p := p) hp2 (d ^ 2 * a) (d ^ 3 * b) hEdisc
  have hsum := twist_sum_legendre_zero (p := p) hp2 a b d hd
  have hInt : ((Fintype.card (shortCurve a b).Point : ℤ) +
      (Fintype.card (shortCurve (d ^ 2 * a) (d ^ 3 * b)).Point : ℤ)) =
      2 * ((p : ℤ) + 1) := by
    rw [hEcard, hEdcard, hsum]
    ring
  exact_mod_cast hInt

-- Part (3): CM j = 1728 supersingular point count (p = 3 mod 4)
theorem j1728_supersingular {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {d : ZMod p} (hd : d ≠ 0) :
    (4 * (-d) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0) ∧
      (shortCurve (-d) 0).Δ ≠ 0 ∧
      Fintype.card (shortCurve (-d) 0).Point = p + 1 := by
  have hp2 : p ≠ 2 := by omega
  have h4 : (4 : ZMod p) ≠ 0 := zmod_four_ne_zero p hp2
  have hdisc : 4 * (-d) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0 := by
    have hrel : 4 * (-d) ^ 3 + 27 * (0 : ZMod p) ^ 2 = -(4 * d ^ 3) := by ring
    rw [hrel]
    exact neg_ne_zero.mpr (mul_ne_zero h4 (pow_ne_zero 3 hd))
  have hΔ : (shortCurve (-d) 0).Δ ≠ 0 := by
    rw [shortCurve_discriminant]
    exact mul_ne_zero (neg_ne_zero.mpr (zmod_sixteen_ne_zero p hp2)) hdisc
  have hF : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hodd : Function.Odd (fun x : ZMod p => x ^ 3 + (-d) * x + 0) := by
    intro x
    ring
  have hsumχ : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-d) * x + 0)) = 0 :=
    quadraticChar_sum_comp_eq_zero_of_odd (F := ZMod p) hF hodd
  have hsumLeg : (∑ x : ZMod p, legendreSym p (((x ^ 3 + (-d) * x + 0).val : ℤ))) = 0 := by
    calc
      (∑ x : ZMod p, legendreSym p (((x ^ 3 + (-d) * x + 0).val : ℤ)))
          = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-d) * x + 0) := by
              exact Finset.sum_congr rfl (fun x _ => ls_val_eq_qc p _)
      _ = 0 := hsumχ
  have hcard := legendre_point_count (p := p) hp2 (-d) 0 hdisc
  refine ⟨hdisc, hΔ, ?_⟩
  have hInt : (Fintype.card (shortCurve (-d) 0).Point : ℤ) = (p : ℤ) + 1 := by
    rw [hcard, hsumLeg]
    ring
  exact_mod_cast hInt

lemma zmod_cube_bijective {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hnotdvd : ¬ 3 ∣ p - 1 := by
    intro h
    have hmod : (p - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  have hcop : Nat.Coprime (Nat.card (ZMod p)ˣ) 3 := by
    rw [hcard, Nat.coprime_comm]
    exact (show Nat.Prime 3 by norm_num).coprime_iff_not_dvd.mpr hnotdvd
  have hcube_inj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro a b hab
    by_cases ha : a = 0
    · subst a
      have hb : b ^ 3 = 0 := by simpa using hab.symm
      exact (eq_zero_of_pow_eq_zero hb).symm
    · by_cases hb : b = 0
      · subst b
        have ha3 : a ^ 3 = 0 := by simpa using hab
        exact eq_zero_of_pow_eq_zero ha3
      · let ua : (ZMod p)ˣ := Units.mk0 a ha
        let ub : (ZMod p)ˣ := Units.mk0 b hb
        have hu : ua ^ 3 = ub ^ 3 := by
          apply Units.ext
          simpa [ua, ub] using hab
        have hinjU : Function.Injective (fun u : (ZMod p)ˣ => u ^ 3) :=
          (Nat.Coprime.pow_left_bijective hcop).1
        have hua : ua = ub := hinjU hu
        simpa [ua, ub] using congrArg Units.val hua
  exact Finite.injective_iff_bijective.mp hcube_inj

-- Part (4): CM j = 0 supersingular point count (p = 2 mod 3)
theorem j0_supersingular {p : ℕ} [Fact p.Prime] (hpge5 : 5 ≤ p) (hp3 : p % 3 = 2)
    {b : ZMod p} (hb : b ≠ 0) :
    (4 * (0 : ZMod p) ^ 3 + 27 * b ^ 2 ≠ 0) ∧
      (shortCurve 0 b).Δ ≠ 0 ∧
      Fintype.card (shortCurve 0 b).Point = p + 1 := by
  have hp2 : p ≠ 2 := by omega
  have hpnot3 : p ≠ 3 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero p hpnot3
  have h27 : (27 : ZMod p) ≠ 0 := by
    have hpow : (27 : ZMod p) = 3 ^ 3 := by norm_num
    rw [hpow]
    exact pow_ne_zero 3 h3
  have hdisc : 4 * (0 : ZMod p) ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hrel : 4 * (0 : ZMod p) ^ 3 + 27 * b ^ 2 = 27 * b ^ 2 := by ring
    rw [hrel]
    exact mul_ne_zero h27 (pow_ne_zero 2 hb)
  have hΔ : (shortCurve 0 b).Δ ≠ 0 := by
    rw [shortCurve_discriminant]
    exact mul_ne_zero (neg_ne_zero.mpr (zmod_sixteen_ne_zero p hp2)) hdisc
  have hcube : Function.Bijective (fun x : ZMod p => x ^ 3) :=
    zmod_cube_bijective (p := p) hp3
  have hsumχ : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + b)) = 0 := by
    have hstep1 : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + b)) =
        ∑ y : ZMod p, quadraticChar (ZMod p) (y + b) := by
      exact Fintype.sum_bijective (fun x : ZMod p => x ^ 3) hcube
        (fun x => quadraticChar (ZMod p) (x ^ 3 + b))
        (fun y => quadraticChar (ZMod p) (y + b))
        (fun x => rfl)
    have htrans : Function.Bijective (fun y : ZMod p => y + b) := by
      apply Finite.injective_iff_bijective.mp
      intro y1 y2 h
      exact add_right_cancel h
    have hstep2 : (∑ y : ZMod p, quadraticChar (ZMod p) (y + b)) =
        ∑ z : ZMod p, quadraticChar (ZMod p) z := by
      exact Fintype.sum_bijective (fun y : ZMod p => y + b) htrans
        (fun y => quadraticChar (ZMod p) (y + b))
        (fun z => quadraticChar (ZMod p) z)
        (fun y => rfl)
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    have hzero := quadraticChar_sum_zero (F := ZMod p) hchar
    rw [hstep1, hstep2, hzero]
  have hsumLeg : (∑ x : ZMod p, legendreSym p (((x ^ 3 + (0 : ZMod p) * x + b).val : ℤ))) = 0 := by
    simp only [zero_mul, add_zero]
    calc
      (∑ x : ZMod p, legendreSym p (((x ^ 3 + b).val : ℤ)))
          = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + b) := by
              exact Finset.sum_congr rfl (fun x _ => ls_val_eq_qc p _)
      _ = 0 := hsumχ
  have hcard := legendre_point_count (p := p) hp2 (0 : ZMod p) b hdisc
  refine ⟨hdisc, hΔ, ?_⟩
  have hInt : (Fintype.card (shortCurve 0 b).Point : ℤ) = (p : ℤ) + 1 := by
    rw [hcard, hsumLeg]
    ring
  exact_mod_cast hInt

end ECDLP.R985
