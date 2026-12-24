import Mathlib

/-!
# T-7701: `μ₆` Automorphism Orbit Census on Prime-Order `j = 0` Curves — Burnside `(r + 5) / 6`

Standalone Lean 4 + Mathlib formalization (`namespace ECDLP.R899J0`, zero `sorry`, standard
axioms only, no `native_decide` or `#` commands) of the exact `μ₆` automorphism orbit census
for prime-order `j = 0` elliptic curves `E(F_p) ≃ ZMod r` (`r` prime, `r > 3`).

Given the GLV cube-root endomorphism `φ` with `φ² + φ + 1 = 0` acting on `E(F_p)` by scalar
eigenvalue `λ : ZMod r` (`λ² + λ + 1 = 0`):
1. **Endomorphism eigenvalue derivation (`glv_eigenvalue_eq_zero`)**:
   In any `ZMod r`-module `G` with generator `P ≠ 0`, `φ(P) = λ • P` and `φ(φ(P)) + φ(P) + P = 0`
   force `λ² + λ + 1 = 0` in `ZMod r`.
2. **Non-degeneracy & Unit Lemma (Parts i–ii)**:
   For prime `r > 3` and `λ² + λ + 1 = 0` in `ZMod r`:
   - `λ ∉ {0, 1, -1}` and `λ² ∉ {1, -1}`,
   - `λ - 1`, `λ + 1`, `λ² - 1`, `λ² + 1`, and `(-1) - 1 = -2` are all units (`IsUnit`) in `ZMod r`.
3. **Order-6 Group Action & Fixed-Point Lemma**:
   Model `μ₆ = {+1, -1, +λ, -λ, +λ², -λ²}` via `Mu6 := Multiplicative (ZMod 6)` with generator
   `ζ = -λ` (`ζ^0 = 1, ζ^1 = -λ, ζ^2 = λ², ζ^3 = -1, ζ^4 = λ, ζ^5 = -λ², ζ^6 = 1`), defining a
   lawful `MulAction Mu6 (ZMod r)` (and module-level annihilator lemmas on `G`).
   Every non-identity element `g ≠ 1` in `μ₆` has `fixedBy (ZMod r) g = {0}` (cardinality `1`),
   while `g = 1` fixes all `r` elements.
4. **Burnside Orbit Census & Orbit-Size Dichotomy (Part iii)**:
   Using Mathlib's Burnside lemma (`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`)
   and Orbit-Stabilizer (`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`):
   - `6 * Fintype.card (orbitRel.Quotient Mu6 (ZMod r)) = r + 5`,
   - `r % 6 = 1` (automatically deduced from the existence of `λ` with `λ² + λ + 1 = 0`),
   - `Fintype.card (orbitRel.Quotient Mu6 (ZMod r)) = (r + 5) / 6 = (r - 1) / 6 + 1`,
   - the origin orbit `orbit Mu6 (0 : ZMod r)` is a singleton (`card = 1`),
   - every non-origin orbit `orbit Mu6 x` (`x ≠ 0`) has exact cardinality `6`.

Scope: exact folded-rho collision-space census (`(r + 5) / 6`, `√6` constant-factor baseline);
makes no `o(√r)` ECDLP claim.
-/

namespace ECDLP.R899J0

/-- The order-6 automorphism group `μ₆ ≃ C₆`, realized as `Multiplicative (ZMod 6)`. -/
abbrev Mu6 : Type := Multiplicative (ZMod 6)

section EigenvalueAndUnits

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Endomorphism eigenvalue derivation: if `P ≠ 0` in a `ZMod r`-module `G` (`r` prime) and
`((λ^2 + λ + 1) : ZMod r) • P = 0` (arising from `(φ² + φ + 1)(P) = O` with `φ(P) = λ • P`),
then `λ^2 + λ + 1 = 0` in `ZMod r`. -/
theorem glv_eigenvalue_eq_zero {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    {P : G} (hP : P ≠ 0) {lam : ZMod r} (hφ : (lam ^ 2 + lam + 1) • P = 0) :
    lam ^ 2 + lam + 1 = 0 :=
  (smul_eq_zero.mp hφ).resolve_right hP

/-- For prime `r > 3`, `2 ≠ 0` in `ZMod r`. -/
theorem two_ne_zero_zmod (hr3 : 3 < r) : (2 : ZMod r) ≠ 0 := by
  intro h
  have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h
  have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For prime `r > 3`, `3 ≠ 0` in `ZMod r`. -/
theorem three_ne_zero_zmod (hr3 : 3 < r) : (3 : ZMod r) ≠ 0 := by
  intro h
  have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h
  have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- From `λ^2 + λ + 1 = 0`, we immediately obtain `λ^3 = 1`. -/
theorem lambda_cube_eq_one {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 := by
  linear_combination (lam - 1) * hlam

/-- From `λ^2 + λ + 1 = 0`, the negative generator `-λ` satisfies `(-λ)^6 = 1`. -/
theorem neg_lambda_pow_six_eq_one {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    (-lam) ^ 6 = 1 := by
  have h3 : lam ^ 3 = 1 := lambda_cube_eq_one hlam
  calc
    (-lam) ^ 6 = (lam ^ 3) ^ 2 := by ring
    _ = 1 := by rw [h3]; ring

/-- Part (i): For prime `r > 3` and `λ^2 + λ + 1 = 0` in `ZMod r`,
`λ ∉ {0, 1, -1}` and `λ^2 ∉ {1, -1}`. -/
theorem lambda_nondegenerate (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ≠ 0 ∧ lam ≠ 1 ∧ lam ≠ -1 ∧ lam ^ 2 ≠ 1 ∧ lam ^ 2 ≠ -1 := by
  have h1 : (1 : ZMod r) ≠ 0 := one_ne_zero
  have h3 : (3 : ZMod r) ≠ 0 := three_ne_zero_zmod hr3
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h] at hlam
    apply h1
    linear_combination hlam
  have hlam1 : lam ≠ 1 := by
    intro h
    rw [h] at hlam
    apply h3
    linear_combination hlam
  have hlamN1 : lam ≠ -1 := by
    intro h
    rw [h] at hlam
    apply h1
    linear_combination hlam
  have hlam2_1 : lam ^ 2 ≠ 1 := by
    intro h
    have h3eq : lam ^ 3 = 1 := lambda_cube_eq_one hlam
    apply hlam1
    calc
      lam = lam * 1 := (mul_one lam).symm
      _ = lam * lam ^ 2 := by rw [h]
      _ = lam ^ 3 := by ring
      _ = 1 := h3eq
  have hlam2_N1 : lam ^ 2 ≠ -1 := by
    intro h
    apply hlam0
    linear_combination hlam - h
  exact ⟨hlam0, hlam1, hlamN1, hlam2_1, hlam2_N1⟩

/-- Part (ii) — Unit lemma: for prime `r > 3` and `λ^2 + λ + 1 = 0` in `ZMod r`,
`λ - 1`, `λ + 1`, `λ^2 - 1`, `λ^2 + 1`, and `(-1) - 1` are all units in `ZMod r`. -/
theorem mu6_diff_units (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    IsUnit (lam - 1) ∧ IsUnit (lam + 1) ∧ IsUnit (lam ^ 2 - 1) ∧
      IsUnit (lam ^ 2 + 1) ∧ IsUnit ((-1 : ZMod r) - 1) := by
  obtain ⟨_, hlam1, hlamN1, hlam2_1, hlam2_N1⟩ := lambda_nondegenerate hr3 hlam
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod hr3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hlam1)
  · exact isUnit_iff_ne_zero.mpr (by intro h; exact hlamN1 (by linear_combination h))
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hlam2_1)
  · exact isUnit_iff_ne_zero.mpr (by intro h; exact hlam2_N1 (by linear_combination h))
  · exact isUnit_iff_ne_zero.mpr (by intro h; exact h2 (by linear_combination -h))

/-- Module-level annihilator lemma (fixed points on `E(F_p)`): for any `ZMod r`-module `G`,
each of the five non-identity scalars `c ∈ {-1, λ, -λ, λ^2, -λ^2}` satisfies
`c • P = P ↔ P = 0`. -/
theorem mu6_nonid_fixed_iff_zero_module {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) (P : G) :
    (((-1 : ZMod r) • P = P ↔ P = 0) ∧
     (lam • P = P ↔ P = 0) ∧
     ((-lam) • P = P ↔ P = 0) ∧
     ((lam ^ 2) • P = P ↔ P = 0) ∧
     ((-(lam ^ 2)) • P = P ↔ P = 0)) := by
  obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := mu6_diff_units hr3 hlam
  have haux : ∀ c : ZMod r, IsUnit (c - 1) → (c • P = P ↔ P = 0) := by
    intro c hc
    constructor
    · intro hfix
      have hsub : (c - 1) • P = 0 := by rw [sub_smul, one_smul, hfix, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left hc.ne_zero
    · intro h0
      rw [h0, smul_zero]
  refine ⟨haux (-1) hu5, haux lam hu1, ?_, haux (lam ^ 2) hu3, ?_⟩
  · apply haux (-lam)
    have : (-lam : ZMod r) - 1 = -(lam + 1) := by ring
    rw [this]
    exact hu2.neg
  · apply haux (-(lam ^ 2))
    have : (-(lam ^ 2) : ZMod r) - 1 = -(lam ^ 2 + 1) := by ring
    rw [this]
    exact hu4.neg

/-! ### Explicit Order-6 Group Action of `μ₆` on `ZMod r` -/

/-- Scalar corresponding to `g ∈ Mu6 = Multiplicative (ZMod 6)` via `(-λ)^k`:
`0 ↦ 1`, `1 ↦ -λ`, `2 ↦ λ^2`, `3 ↦ -1`, `4 ↦ λ`, `5 ↦ -λ^2`. -/
def mu6Scalar (lam : ZMod r) (g : Mu6) : ZMod r :=
  (-lam) ^ (Multiplicative.toAdd g).val

theorem neg_lambda_pow_mod_six {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) (n : ℕ) :
    (-lam) ^ (n % 6) = (-lam) ^ n := by
  have h6 : (-lam) ^ 6 = 1 := neg_lambda_pow_six_eq_one hlam
  conv_rhs => rw [← Nat.div_add_mod n 6]
  rw [pow_add, pow_mul, h6, one_pow, one_mul]

/-- Explicit enumeration of the 6 elements of `μ₆ = {+1, -1, +λ, -λ, +λ^2, -λ^2}`. -/
theorem mu6Scalar_values {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    mu6Scalar lam (Multiplicative.ofAdd (0 : ZMod 6)) = 1 ∧
    mu6Scalar lam (Multiplicative.ofAdd (1 : ZMod 6)) = -lam ∧
    mu6Scalar lam (Multiplicative.ofAdd (2 : ZMod 6)) = lam ^ 2 ∧
    mu6Scalar lam (Multiplicative.ofAdd (3 : ZMod 6)) = -1 ∧
    mu6Scalar lam (Multiplicative.ofAdd (4 : ZMod 6)) = lam ∧
    mu6Scalar lam (Multiplicative.ofAdd (5 : ZMod 6)) = -(lam ^ 2) := by
  have h3 : lam ^ 3 = 1 := lambda_cube_eq_one hlam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mu6Scalar, toAdd_ofAdd]
    change (-lam) ^ 0 = 1
    ring
  · simp only [mu6Scalar, toAdd_ofAdd]
    change (-lam) ^ 1 = -lam
    ring
  · simp only [mu6Scalar, toAdd_ofAdd]
    change (-lam) ^ 2 = lam ^ 2
    ring
  · simp only [mu6Scalar, toAdd_ofAdd]
    change (-lam) ^ 3 = -1
    calc
      (-lam) ^ 3 = -(lam ^ 3) := by ring
      _ = -1 := by rw [h3]
  · simp only [mu6Scalar, toAdd_ofAdd]
    change (-lam) ^ 4 = lam
    calc
      (-lam) ^ 4 = lam * lam ^ 3 := by ring
      _ = lam := by rw [h3, mul_one]
  · simp only [mu6Scalar, toAdd_ofAdd]
    change (-lam) ^ 5 = -(lam ^ 2)
    calc
      (-lam) ^ 5 = -(lam ^ 2 * lam ^ 3) := by ring
      _ = -(lam ^ 2) := by rw [h3, mul_one]

/-- Every non-identity `g ≠ 1` in `Mu6` has `mu6Scalar lam g ≠ 1` (hence `mu6Scalar lam g - 1`
is a unit in `ZMod r`). -/
theorem mu6Scalar_ne_one_of_ne_one (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0)
    {g : Mu6} (hg : g ≠ 1) :
    mu6Scalar lam g ≠ 1 := by
  obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := mu6_diff_units hr3 hlam
  obtain ⟨_, hv1, hv2, hv3, hv4, hv5⟩ := mu6Scalar_values hlam
  have hcases : ∀ k : ZMod 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  have hgk : ∀ k : ZMod 6, Multiplicative.toAdd g = k → g = Multiplicative.ofAdd k := by
    intro k hk
    rw [← hk, ofAdd_toAdd]
  rcases hcases (Multiplicative.toAdd g) with hk | hk | hk | hk | hk | hk
  · exact absurd (hgk 0 hk) hg
  · rw [hgk 1 hk, hv1]; intro h; exact hu2.ne_zero (by linear_combination -h)
  · rw [hgk 2 hk, hv2]; exact sub_ne_zero.mp hu3.ne_zero
  · rw [hgk 3 hk, hv3]; exact sub_ne_zero.mp hu5.ne_zero
  · rw [hgk 4 hk, hv4]; exact sub_ne_zero.mp hu1.ne_zero
  · rw [hgk 5 hk, hv5]; intro h; exact hu4.ne_zero (by linear_combination -h)

/-- Lawful `MulAction` of `Mu6 = Multiplicative (ZMod 6)` on `ZMod r` via `g • x = mu6Scalar lam g * x`. -/
def mu6Action (lam : ZMod r) (hlam : lam ^ 2 + lam + 1 = 0) : MulAction Mu6 (ZMod r) where
  smul g x := mu6Scalar lam g * x
  one_smul x := by
    change mu6Scalar lam (Multiplicative.ofAdd (0 : ZMod 6)) * x = x
    simp [mu6Scalar]
  mul_smul g₁ g₂ x := by
    change mu6Scalar lam (g₁ * g₂) * x = mu6Scalar lam g₁ * (mu6Scalar lam g₂ * x)
    rw [← mul_assoc]
    congr 1
    unfold mu6Scalar
    rw [toAdd_mul, ZMod.val_add, neg_lambda_pow_mod_six hlam, pow_add]

/-! ### Fixed-Point Lemma, Burnside Orbit Census `(r + 5) / 6`, and Orbit-Size Dichotomy -/

/-- Fixed-point characterization for every non-identity `g ≠ 1` in `Mu6`:
`fixedBy (ZMod r) g = {0}`, hence `Fintype.card (fixedBy (ZMod r) g) = 1`. -/
theorem mu6_fixedBy_ne_one (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0)
    {g : Mu6} (hg : g ≠ 1) :
    letI : MulAction Mu6 (ZMod r) := mu6Action lam hlam
    ∀ x : ZMod r, x ∈ MulAction.fixedBy (ZMod r) g ↔ x = 0 := by
  let _ : MulAction Mu6 (ZMod r) := mu6Action lam hlam
  intro x
  change mu6Scalar lam g * x = x ↔ x = 0
  have hne : mu6Scalar lam g - 1 ≠ 0 := sub_ne_zero.mpr (mu6Scalar_ne_one_of_ne_one hr3 hlam hg)
  constructor
  · intro hfix
    have hmul : (mu6Scalar lam g - 1) * x = 0 := by linear_combination hfix
    exact (mul_eq_zero.mp hmul).resolve_left hne
  · intro hx
    rw [hx, mul_zero]

/-- Burnside sum identity: `∑ g : Mu6, |Fix(g)| = r + 5`. -/
theorem mu6_sum_card_fixedBy (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    letI : MulAction Mu6 (ZMod r) := mu6Action lam hlam
    (∑ g : Mu6, Fintype.card (MulAction.fixedBy (ZMod r) g)) = r + 5 := by
  let _ : MulAction Mu6 (ZMod r) := mu6Action lam hlam
  have : NeZero r := ⟨(Fact.out : Nat.Prime r).ne_zero⟩
  have h1 : Fintype.card (MulAction.fixedBy (ZMod r) (1 : Mu6)) = r := by
    have hset : MulAction.fixedBy (ZMod r) (1 : Mu6) = Set.univ := by
      ext x
      simp
    rw [← Nat.card_eq_fintype_card, hset, Nat.card_eq_fintype_card]
    simp [ZMod.card]
  have hne : ∀ g : Mu6, g ≠ 1 → Fintype.card (MulAction.fixedBy (ZMod r) g) = 1 := by
    intro g hg
    have hset : MulAction.fixedBy (ZMod r) g = ({0} : Set (ZMod r)) := by
      ext x
      simpa using mu6_fixedBy_ne_one hr3 hlam hg x
    rw [← Nat.card_eq_fintype_card, hset]
    simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Mu6)), h1]
  have hsum : (∑ g ∈ Finset.univ.erase (1 : Mu6), Fintype.card (MulAction.fixedBy (ZMod r) g)) = 5 := by
    calc
      (∑ g ∈ Finset.univ.erase (1 : Mu6), Fintype.card (MulAction.fixedBy (ZMod r) g))
          = ∑ _g ∈ Finset.univ.erase (1 : Mu6), 1 := by
            apply Finset.sum_congr rfl
            intro g hg
            exact hne g (Finset.ne_of_mem_erase hg)
      _ = (Finset.univ.erase (1 : Mu6)).card := by simp
      _ = Fintype.card Mu6 - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ = 5 := by decide
  rw [hsum]

/-- Burnside orbit census theorem (Part iii): for prime `r > 3` with `λ^2 + λ + 1 = 0` in `ZMod r`:
1. `6 * #orbits = r + 5` (via Mathlib's Burnside lemma),
2. `r % 6 = 1`,
3. `#orbits = (r + 5) / 6 = (r - 1) / 6 + 1`. -/
theorem mu6_burnside_orbit_count (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    letI : MulAction Mu6 (ZMod r) := mu6Action lam hlam
    letI : Fintype (MulAction.orbitRel.Quotient Mu6 (ZMod r)) := Fintype.ofFinite _
    Fintype.card (MulAction.orbitRel.Quotient Mu6 (ZMod r)) * 6 = r + 5 ∧
      r % 6 = 1 ∧
      Fintype.card (MulAction.orbitRel.Quotient Mu6 (ZMod r)) = (r + 5) / 6 ∧
      Fintype.card (MulAction.orbitRel.Quotient Mu6 (ZMod r)) = (r - 1) / 6 + 1 := by
  let _ : MulAction Mu6 (ZMod r) := mu6Action lam hlam
  let _ : Fintype (MulAction.orbitRel.Quotient Mu6 (ZMod r)) := Fintype.ofFinite _
  have : NeZero r := ⟨(Fact.out : Nat.Prime r).ne_zero⟩
  have hburn :
      (∑ g : Mu6, Fintype.card (MulAction.fixedBy (ZMod r) g)) =
        Fintype.card (MulAction.orbitRel.Quotient Mu6 (ZMod r)) * Fintype.card Mu6 :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Mu6 (ZMod r)
  have hsum : (∑ g : Mu6, Fintype.card (MulAction.fixedBy (ZMod r) g)) = r + 5 :=
    mu6_sum_card_fixedBy hr3 hlam
  have hcard6 : Fintype.card Mu6 = 6 := by decide
  have heq : Fintype.card (MulAction.orbitRel.Quotient Mu6 (ZMod r)) * 6 = r + 5 := by
    rw [hcard6] at hburn
    linarith
  refine ⟨heq, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Orbit-size dichotomy: under the `μ₆` action on `ZMod r` (`r` prime, `r > 3`, `λ^2 + λ + 1 = 0`),
1. The origin orbit `orbit Mu6 0` is a singleton (`Nat.card = 1`, `orbit = {0}`),
2. Every nonzero element `x ≠ 0` has trivial stabilizer (`card = 1`) and exact orbit size `6`. -/
theorem mu6_orbit_size_dichotomy (hr3 : 3 < r) {lam : ZMod r} (hlam : lam ^ 2 + lam + 1 = 0) :
    letI : MulAction Mu6 (ZMod r) := mu6Action lam hlam
    MulAction.orbit Mu6 (0 : ZMod r) = ({0} : Set (ZMod r)) ∧
      Nat.card (MulAction.orbit Mu6 (0 : ZMod r)) = 1 ∧
      ∀ x : ZMod r, x ≠ 0 → Nat.card (MulAction.orbit Mu6 x) = 6 := by
  let _ : MulAction Mu6 (ZMod r) := mu6Action lam hlam
  have : NeZero r := ⟨(Fact.out : Nat.Prime r).ne_zero⟩
  have hcard6 : Nat.card Mu6 = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have horb0 : MulAction.orbit Mu6 (0 : ZMod r) = ({0} : Set (ZMod r)) := by
    ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      change mu6Scalar lam g * 0 = 0
      ring
    · rintro rfl
      exact ⟨1, by change mu6Scalar lam 1 * 0 = 0; ring⟩
  refine ⟨horb0, ?_, ?_⟩
  · rw [horb0]
    simp
  · intro x hx
    have hstab : (MulAction.stabilizer Mu6 x : Set Mu6) = ({1} : Set Mu6) := by
      ext g
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_singleton_iff]
      constructor
      · intro hg
        by_contra hne
        have h0 := (mu6_fixedBy_ne_one hr3 hlam hne x).mp hg
        exact hx h0
      · rintro rfl
        exact one_smul Mu6 x
    have hstab_card : Nat.card (MulAction.stabilizer Mu6 x) = 1 := by
      have : Nat.card (MulAction.stabilizer Mu6 x : Set Mu6) = 1 := by
        rw [hstab]
        simp
      simpa using this
    open Classical in
    have horb_stab :
        Nat.card (MulAction.orbit Mu6 x) * Nat.card (MulAction.stabilizer Mu6 x) =
          Nat.card Mu6 := by
      simpa only [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group Mu6 x
    rw [hstab_card, mul_one, hcard6] at horb_stab
    exact horb_stab

end EigenvalueAndUnits

end ECDLP.R899J0
