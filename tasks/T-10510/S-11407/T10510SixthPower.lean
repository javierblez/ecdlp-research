import Mathlib

/-!
# T-10510: Sixth-power class partition of `F_p^*` and the induced bijection `psi_u`

For a prime `p` with `6 ∣ p - 1`, we formalize the equivalence relation
`b ~ b'` iff `b' / b` is a sixth power in `F_p^*`, prove that there are exactly
six equivalence classes, each of cardinality `(p - 1) / 6`, and prove that
`psi_u(x, y) = (u^2 x, u^3 y)` is a bijection from the affine points of
`y^2 = x^3 + b` onto those of `y^2 = x^3 + u^6 b`, extending to projective
points (represented as `Option` of affine points, with `none` as infinity) by
fixing the point at infinity.
-/

namespace ECDLP.R10510

open scoped Classical

/-! ## Part 1: The sixth-power equivalence relation on `F_p^*` -/

section MultiplicativeGroup

variable {p : ℕ} [Fact p.Prime]

/-- The subgroup of sixth powers in the multiplicative group `(ZMod p)^*`. -/
def sixthPowerSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ :=
  (powMonoidHom 6 : (ZMod p)ˣ →* (ZMod p)ˣ).range

/-- Membership in the sixth-power subgroup, written as an explicit six power. -/
theorem mem_sixthPowerSubgroup_iff (x : (ZMod p)ˣ) :
    x ∈ sixthPowerSubgroup p ↔ ∃ a : (ZMod p)ˣ, x = a ^ 6 := by
  rw [sixthPowerSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by simpa [powMonoidHom_apply] using ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by simp [powMonoidHom_apply]⟩

/-- The relation `b ~ b'` iff `b' / b` is a sixth power in `F_p^*`. -/
def SixthRel (b b' : (ZMod p)ˣ) : Prop :=
  ∃ a : (ZMod p)ˣ, b' * b⁻¹ = a ^ 6

theorem sixthRel_iff_mem_range (b b' : (ZMod p)ˣ) :
    SixthRel b b' ↔ b' * b⁻¹ ∈ sixthPowerSubgroup p := by
  rw [mem_sixthPowerSubgroup_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, ha⟩

theorem sixthRel_refl (b : (ZMod p)ˣ) : SixthRel b b := by
  refine ⟨1, ?_⟩
  simp

theorem sixthRel_symm {b b' : (ZMod p)ˣ} (h : SixthRel b b') : SixthRel b' b := by
  rcases h with ⟨a, ha⟩
  refine ⟨a⁻¹, ?_⟩
  calc
    b * b'⁻¹ = (b' * b⁻¹)⁻¹ := by
      rw [mul_inv_rev, inv_inv]
    _ = (a ^ 6)⁻¹ := by rw [ha]
    _ = (a⁻¹) ^ 6 := by rw [inv_pow]

theorem sixthRel_trans {b b' b'' : (ZMod p)ˣ}
    (h₁ : SixthRel b b') (h₂ : SixthRel b' b'') : SixthRel b b'' := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨c, hc⟩
  refine ⟨c * a, ?_⟩
  calc
    b'' * b⁻¹ = (b'' * b'⁻¹) * (b' * b⁻¹) := by
      symm
      rw [mul_assoc, inv_mul_cancel_left]
    _ = c ^ 6 * a ^ 6 := by rw [hc, ha]
    _ = (c * a) ^ 6 := by rw [mul_pow]

/-- The setoid induced by the sixth-power relation. -/
def sixthSetoid (p : ℕ) [Fact p.Prime] : Setoid (ZMod p)ˣ where
  r := SixthRel
  iseqv := ⟨sixthRel_refl, sixthRel_symm, sixthRel_trans⟩

/-- The quotient of `F_p^*` by the sixth-power relation is equivalent to the
coset quotient by the sixth-power subgroup. -/
noncomputable def sixthQuotEquivQuotientGroup (p : ℕ) [Fact p.Prime] :
    Quotient (sixthSetoid p) ≃ (ZMod p)ˣ ⧸ sixthPowerSubgroup p :=
  (Quotient.congr (Equiv.refl (ZMod p)ˣ) (fun b b' => by
    change SixthRel b b' ↔ QuotientGroup.rightRel (sixthPowerSubgroup p) b b'
    rw [sixthRel_iff_mem_range, QuotientGroup.rightRel_apply])).trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (sixthPowerSubgroup p))

/-- For `p ≡ 1 (mod 6)`, the sixth-power relation has exactly six classes. -/
theorem sixthRel_class_count (h6 : 6 ∣ p - 1) :
    Nat.card (Quotient (sixthSetoid p)) = 6 := by
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  have hindex : (sixthPowerSubgroup p).index = 6 := by
    rw [sixthPowerSubgroup, IsCyclic.index_powMonoidHom_range]
    rw [hcard, Nat.gcd_eq_right h6]
  calc
    Nat.card (Quotient (sixthSetoid p)) =
        Nat.card ((ZMod p)ˣ ⧸ sixthPowerSubgroup p) :=
      Nat.card_congr (sixthQuotEquivQuotientGroup p)
    _ = (sixthPowerSubgroup p).index := (Subgroup.index_eq_card (sixthPowerSubgroup p)).symm
    _ = 6 := hindex

/-- The left translation `h ↦ h * b` gives a bijection between the sixth-power
subgroup and every equivalence class of the sixth-power relation. -/
noncomputable def sixthClassEquiv (b : (ZMod p)ˣ) :
    sixthPowerSubgroup p ≃ {x : (ZMod p)ˣ // SixthRel b x} where
  toFun h := by
    classical
    have hex : ∃ a : (ZMod p)ˣ, (h : (ZMod p)ˣ) = a ^ 6 :=
      (mem_sixthPowerSubgroup_iff (h : (ZMod p)ˣ)).1 h.2
    let a : (ZMod p)ˣ := Classical.choose hex
    have ha : (h : (ZMod p)ˣ) = a ^ 6 := Classical.choose_spec hex
    refine ⟨(h : (ZMod p)ˣ) * b, ?_⟩
    refine ⟨a, ?_⟩
    calc
      ((h : (ZMod p)ˣ) * b) * b⁻¹ = (h : (ZMod p)ˣ) := by
        rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = a ^ 6 := ha
  invFun x := by
    refine ⟨x.1 * b⁻¹, ?_⟩
    rw [mem_sixthPowerSubgroup_iff]
    rcases x.2 with ⟨a, ha⟩
    exact ⟨a, ha⟩
  left_inv h := by
    apply Subtype.ext
    change ((h : (ZMod p)ˣ) * b) * b⁻¹ = (h : (ZMod p)ˣ)
    rw [mul_assoc, mul_inv_cancel, mul_one]
  right_inv x := by
    apply Subtype.ext
    change (x.1 * b⁻¹) * b = x.1
    rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Every equivalence class of the sixth-power relation has cardinality
`(p - 1) / 6`. -/
theorem sixthRel_class_card (h6 : 6 ∣ p - 1) (b : (ZMod p)ˣ) :
    Nat.card {x : (ZMod p)ˣ // SixthRel b x} = (p - 1) / 6 := by
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  have hHcard : Nat.card (sixthPowerSubgroup p) = (p - 1) / 6 := by
    rw [sixthPowerSubgroup, IsCyclic.card_powMonoidHom_range]
    rw [hcard, Nat.gcd_eq_right h6]
  calc
    Nat.card {x : (ZMod p)ˣ // SixthRel b x} =
        Nat.card (sixthPowerSubgroup p) :=
      (Nat.card_congr (sixthClassEquiv b)).symm
    _ = (p - 1) / 6 := hHcard

/-- Combined statement: six classes in total and uniform class size. -/
theorem sixthRel_classification (h6 : 6 ∣ p - 1) :
    Nat.card (Quotient (sixthSetoid p)) = 6 ∧
      ∀ b : (ZMod p)ˣ,
        Nat.card {x : (ZMod p)ˣ // SixthRel b x} = (p - 1) / 6 :=
  ⟨sixthRel_class_count h6, sixthRel_class_card h6⟩

/-- `p ≡ 1 (mod 6)` implies `6 ∣ p - 1`. -/
theorem six_dvd_sub_one_of_mod_eq_one (hp : p % 6 = 1) : 6 ∣ p - 1 := by
  have hdiv := Nat.div_add_mod p 6
  rw [hp] at hdiv
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨p / 6, ?_⟩
  omega

/-- The class partition theorem stated directly with the hypothesis
`p ≡ 1 (mod 6)`. -/
theorem sixthRel_classification_of_mod_eq_one (hp : p % 6 = 1) :
    Nat.card (Quotient (sixthSetoid p)) = 6 ∧
      ∀ b : (ZMod p)ˣ,
        Nat.card {x : (ZMod p)ˣ // SixthRel b x} = (p - 1) / 6 :=
  sixthRel_classification (six_dvd_sub_one_of_mod_eq_one hp)

end MultiplicativeGroup

/-! ## Part 2: The affine curve, `psi_u`, and projective extension -/

section CurveRescaling

variable {p : ℕ} [Fact p.Prime]

/-- The curve equation for `E_b : y^2 = x^3 + b`. -/
def OnCurve (b : ZMod p) (x y : ZMod p) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Affine points of `E_b : y^2 = x^3 + b`. -/
abbrev AffinePoint (p : ℕ) [Fact p.Prime] (b : ZMod p) :=
  {q : ZMod p × ZMod p // OnCurve (p := p) b q.1 q.2}

/-- Projective points of `E_b`, represented as affine points with an additional
point at infinity (`none`). -/
abbrev ProjectivePoint (p : ℕ) [Fact p.Prime] (b : ZMod p) :=
  Option (AffinePoint p b)

/-- The coordinate map `psi_u(x, y) = (u^2 x, u^3 y)` on pairs. -/
def psiPair (u : ZMod p) (q : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (u ^ 2 * q.1, u ^ 3 * q.2)

/-- Curve-equation preservation identity for `psi_u`. -/
theorem curve_preservation (u b x y : ZMod p) (h : OnCurve b x y) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by
  calc
    (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 + b) := by rw [h]
    _ = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by ring

/-- `psi_u` maps affine points of `E_b` to affine points of `E_{u^6 b}`. -/
def psiAffine (u b : ZMod p) :
    AffinePoint p b → AffinePoint p (u ^ 6 * b) :=
  fun q => ⟨psiPair u q.1, by
    exact curve_preservation u b q.1.1 q.1.2 q.2⟩

/-- The inverse rescaling map, using `u⁻¹`, for `u ≠ 0`. -/
def psiAffineInv (u b : ZMod p) (hu : u ≠ 0) :
    AffinePoint p (u ^ 6 * b) → AffinePoint p b :=
  fun q => ⟨((u⁻¹) ^ 2 * q.1.1, (u⁻¹) ^ 3 * q.1.2), by
    have hu6 : (u⁻¹) ^ 6 * u ^ 6 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hu, one_pow]
    calc
      ((u⁻¹) ^ 3 * q.1.2) ^ 2 = (u⁻¹) ^ 6 * q.1.2 ^ 2 := by ring
      _ = (u⁻¹) ^ 6 * (q.1.1 ^ 3 + u ^ 6 * b) := by rw [q.2]
      _ = ((u⁻¹) ^ 6 * q.1.1 ^ 3) + ((u⁻¹) ^ 6 * u ^ 6) * b := by ring
      _ = ((u⁻¹) ^ 2 * q.1.1) ^ 3 + b := by
        rw [hu6, one_mul]
        ring⟩

/-- `psi_u` is an equivalence (bijection) between the affine point sets. -/
noncomputable def psiAffineEquiv (u b : ZMod p) (hu : u ≠ 0) :
    AffinePoint p b ≃ AffinePoint p (u ^ 6 * b) where
  toFun := psiAffine u b
  invFun := psiAffineInv u b hu
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change (u⁻¹) ^ 2 * (u ^ 2 * q.1.1) = q.1.1
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
    · change (u⁻¹) ^ 3 * (u ^ 3 * q.1.2) = q.1.2
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change u ^ 2 * ((u⁻¹) ^ 2 * q.1.1) = q.1.1
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul]
    · change u ^ 3 * ((u⁻¹) ^ 3 * q.1.2) = q.1.2
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul]

theorem psiAffine_injective (u b : ZMod p) (hu : u ≠ 0) :
    Function.Injective (psiAffine u b) :=
  (psiAffineEquiv u b hu).injective

theorem psiAffine_surjective (u b : ZMod p) (hu : u ≠ 0) :
    Function.Surjective (psiAffine u b) :=
  (psiAffineEquiv u b hu).surjective

theorem psiAffine_bijective (u b : ZMod p) (hu : u ≠ 0) :
    Function.Bijective (psiAffine u b) :=
  (psiAffineEquiv u b hu).bijective

theorem psi_inv_left (u b : ZMod p) (hu : u ≠ 0) (q : AffinePoint p b) :
    psiAffineInv u b hu (psiAffine u b q) = q :=
  (psiAffineEquiv u b hu).left_inv q

theorem psi_inv_right (u b : ZMod p) (hu : u ≠ 0) (q : AffinePoint p (u ^ 6 * b)) :
    psiAffine u b (psiAffineInv u b hu q) = q :=
  (psiAffineEquiv u b hu).right_inv q

/-- Extension of `psi_u` to projective points, fixing the point at infinity. -/
def psiProjective (u b : ZMod p) :
    ProjectivePoint p b → ProjectivePoint p (u ^ 6 * b) :=
  Option.map (psiAffine u b)

/-- `psi_u` maps the point at infinity to the point at infinity. -/
theorem psiProjective_preserves_infinity (u b : ZMod p) :
    psiProjective u b none = none := rfl

/-- Only the point at infinity is mapped to the point at infinity. -/
theorem psiProjective_eq_none_iff (u b : ZMod p) (P : ProjectivePoint p b) :
    psiProjective u b P = none ↔ P = none := by
  cases P with
  | none => simp [psiProjective]
  | some q => simp [psiProjective]

/-- `psi_u` extends to a bijection on the projective point sets. -/
noncomputable def psiProjectiveEquiv (u b : ZMod p) (hu : u ≠ 0) :
    ProjectivePoint p b ≃ ProjectivePoint p (u ^ 6 * b) :=
  Equiv.optionCongr (psiAffineEquiv u b hu)

theorem psiProjective_injective (u b : ZMod p) (hu : u ≠ 0) :
    Function.Injective (psiProjective u b) :=
  (psiProjectiveEquiv u b hu).injective

theorem psiProjective_surjective (u b : ZMod p) (hu : u ≠ 0) :
    Function.Surjective (psiProjective u b) :=
  (psiProjectiveEquiv u b hu).surjective

theorem psiProjective_bijective (u b : ZMod p) (hu : u ≠ 0) :
    Function.Bijective (psiProjective u b) :=
  (psiProjectiveEquiv u b hu).bijective

/-- Bundled completion statement for the curve-rescaling part. -/
theorem psi_bij_and_infinity (u b : ZMod p) (hu : u ≠ 0) :
    Function.Bijective (psiAffine u b) ∧
      Function.Bijective (psiProjective u b) ∧
      psiProjective u b none = none :=
  ⟨psiAffine_bijective u b hu, psiProjective_bijective u b hu,
    psiProjective_preserves_infinity u b⟩

end CurveRescaling

end ECDLP.R10510
