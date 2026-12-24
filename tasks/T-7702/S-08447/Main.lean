import Mathlib

/-!
# T-7702: `x^3`-Certificate Bijection — One `μ₆`-Orbit per Cube `u` with `u + b` a Nonzero Square

Standalone Lean 4 + Mathlib formalization (`namespace ECDLP.R899J0`, zero `sorry`, standard
axioms only, no `native_decide` or `#` commands) of the `x^3`-certificate bijection for the
order-6 automorphism action `μ₆ = {±1, ±φ, ±φ²}` on `j = 0` curves `E_b : y^2 = x^3 + b`
over fields `F` (with `char F ≠ 2, 3`, `β^2 + β + 1 = 0`, `b` a non-square, and no rational
2-torsion `x^3 + b ≠ 0`) and finite prime fields `F = ZMod p` (`p ≡ 1 (mod 6)`).

Main results:
1. **Cube-root factorization (`cube_sub_one_factor`, `cube_eq_one_iff`)**:
   `t^3 - 1 = (t - 1)(t^2 + t + 1) = (t - 1)(t - β)(t - β^2)`, so `t^3 = 1 ↔ t ∈ {1, β, β^2}`.
2. **Automorphism action & certificate well-definedness (Part i)**:
   Lawful `MulAction Mu6 (AffinePt F b)` via `(s, k) • (x, y) = (β^k x, (-1)^s y)`.
   The certificate `cert (x, y) = x^3` lands in `CertSet F b = {u | IsCube u ∧ IsNonzeroSquare (u + b)}`
   (excluding `u = 0` and `u + b = 0`) and is invariant on every `μ₆`-orbit (`cert_smul`).
3. **Orbit injectivity (Part ii)**:
   `same_orbit_iff_cert_eq`: two affine points `(x, y)` and `(x', y')` on `E_b` lie in the same
   `μ₆`-orbit if and only if `x^3 = x'^3` (reducing orbit testing to 1 field equality instead
   of 6 point comparisons).
4. **Surjectivity, Exact Bijection & 6-Point Fibers (Part iii)**:
   - `certOrbitEquiv`: explicit bijection `orbitRel.Quotient Mu6 (AffinePt F b) ≃ CertSet F b`.
   - `cert_fiber_eq_orbit` & `cert_fiber_card_eq_six`: every `u ∈ CertSet F b` lifts to a single
     `μ₆`-orbit of exact cardinality `6`.
5. **Exact Count `|U| = (r - 1) / 6` & Cubic + Quadratic Residue Testing (Part iv)**:
   - Over `ZMod p` (`p > 3` prime, `p % 6 = 1`, `#AffinePt = r - 1`):
     `certSet_card_eq`: `6 * Fintype.card (CertSet (ZMod p) b) = r - 1`,
     `Fintype.card (CertSet (ZMod p) b) = (r - 1) / 6`, and `|U| + 1 = (r + 5) / 6`.
   - `exists_pow_eq_iff_euler` & `mem_certSet_iff_euler_criteria`:
     `u ∈ CertSet (ZMod p) b ↔ u ≠ 0 ∧ u + b ≠ 0 ∧ u^((p-1)/3) = 1 ∧ (u+b)^((p-1)/2) = 1`,
     characterizing folded-walk state membership by one cubic-residue plus one quadratic-residue test.

Scope: folded-rho state-space certificate bijection (`√6` constant factor); no `o(√r)` ECDLP claim.
-/

namespace ECDLP.R899J0

/-- Order-6 automorphism group `μ₆ ≃ C₂ × C₃` acting on affine points of `y^2 = x^3 + b`. -/
abbrev Mu6Geom : Type := Multiplicative (ZMod 2 × ZMod 3)

/-- Affine points `(x, y)` of the `j = 0` curve `E_b : y^2 = x^3 + b` over a field `F`. -/
def AffinePt (F : Type*) [Field F] (b : F) : Type _ :=
  { P : F × F // P.2 ^ 2 = P.1 ^ 3 + b }

/-- Certificate set `U = { u ∈ F | u is a cube ∧ u + b is a nonzero square }`. -/
def CertSet (F : Type*) [Field F] (b : F) : Set F :=
  { u : F | (∃ x : F, x ^ 3 = u) ∧ (∃ y : F, y ≠ 0 ∧ y ^ 2 = u + b) }

/-- The `x^3`-certificate map sending an affine point `(x, y)` to `u = x^3`. -/
def certMap {F : Type*} [Field F] {b : F} (P : AffinePt F b) : F :=
  P.1.1 ^ 3

section FieldCertificate

variable {F : Type*} [Field F]

/-! ### Part 0: Cube-Root Factorization `t^3 - 1 = (t - 1)(t^2 + t + 1) = (t - 1)(t - β)(t - β^2)` -/

theorem beta_cube_eq_one {β : F} (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  linear_combination (β - 1) * hβ

theorem beta_ne_one {β : F} (hβ : β ^ 2 + β + 1 = 0) (h3 : (3 : F) ≠ 0) : β ≠ 1 := by
  intro h
  rw [h] at hβ
  exact h3 (by linear_combination hβ)

theorem beta_sq_ne_one {β : F} (hβ : β ^ 2 + β + 1 = 0) (h3 : (3 : F) ≠ 0) : β ^ 2 ≠ 1 := by
  intro h
  apply beta_ne_one hβ h3
  have h3eq := beta_cube_eq_one hβ
  calc
    β = β * 1 := (mul_one β).symm
    _ = β * β ^ 2 := by rw [h]
    _ = β ^ 3 := by ring
    _ = 1 := h3eq

theorem beta_pow_mod_three {β : F} (hβ : β ^ 2 + β + 1 = 0) (n : ℕ) :
    β ^ (n % 3) = β ^ n := by
  have h3 := beta_cube_eq_one hβ
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, h3, one_pow, one_mul]

theorem neg_one_pow_mod_two (n : ℕ) :
    ((-1 : F) ^ (n % 2)) = (-1 : F) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 2]
  rw [pow_add, pow_mul]
  have h2 : (-1 : F) ^ 2 = 1 := by ring
  rw [h2, one_pow, one_mul]

/-- Exact factorization `t^3 - 1 = (t - 1) * (t^2 + t + 1)`. -/
theorem cube_sub_one_factor (t : F) :
    t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by
  ring

/-- Exact quadratic factorization `t^2 + t + 1 = (t - β) * (t - β^2)` when `β^2 + β + 1 = 0`. -/
theorem quad_factor_beta {β : F} (hβ : β ^ 2 + β + 1 = 0) (t : F) :
    t ^ 2 + t + 1 = (t - β) * (t - β ^ 2) := by
  have h3 := beta_cube_eq_one hβ
  linear_combination t * hβ - h3

/-- Full root classification of `t^3 = 1`: `t^3 = 1 ↔ t = 1 ∨ t = β ∨ t = β^2`. -/
theorem cube_eq_one_iff {β : F} (hβ : β ^ 2 + β + 1 = 0) (t : F) :
    t ^ 3 = 1 ↔ t = 1 ∨ t = β ∨ t = β ^ 2 := by
  have hfac : t ^ 3 - 1 = (t - 1) * ((t - β) * (t - β ^ 2)) := by
    rw [cube_sub_one_factor, quad_factor_beta hβ]
  constructor
  · intro ht
    have h0 : (t - 1) * ((t - β) * (t - β ^ 2)) = 0 := by
      rw [← hfac, ht, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h23
    · left; exact sub_eq_zero.mp h1
    · rcases mul_eq_zero.mp h23 with h2 | h3
      · right; left; exact sub_eq_zero.mp h2
      · right; right; exact sub_eq_zero.mp h3
  · intro h
    have h0 : (t - 1) * ((t - β) * (t - β ^ 2)) = 0 := by
      rcases h with rfl | rfl | rfl <;> ring
    rw [← hfac] at h0
    exact sub_eq_zero.mp h0

/-! ### Part (i): `μ₆` Action on `AffinePt F b`, Coordinate Non-Vanishing, & Orbit Invariance -/

/-- When `b` is a non-square, every affine point `(x, y)` on `y^2 = x^3 + b` has `x ≠ 0`. -/
theorem affinePt_x_ne_zero {b : F} (hb_nonsq : ∀ y : F, y ^ 2 ≠ b) (P : AffinePt F b) :
    P.1.1 ≠ 0 := by
  intro hx
  have hy := P.2
  rw [hx] at hy
  apply hb_nonsq P.1.2
  linear_combination hy

/-- When `-b` is not a cube (no rational 2-torsion), every affine point `(x, y)` has `y ≠ 0`. -/
theorem affinePt_y_ne_zero {b : F} (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0) (P : AffinePt F b) :
    P.1.2 ≠ 0 := by
  intro hy
  have heq := P.2
  rw [hy] at heq
  apply hb_no2 P.1.1
  linear_combination -heq

/-- Under `b` non-square, `0 ∉ CertSet F b`. -/
theorem zero_not_mem_certSet {b : F} (hb_nonsq : ∀ y : F, y ^ 2 ≠ b) :
    (0 : F) ∉ CertSet F b := by
  rintro ⟨_, ⟨y, _, hy⟩⟩
  apply hb_nonsq y
  linear_combination hy

/-- Every affine point `(x, y)` on `E_b` (no 2-torsion) maps into `CertSet F b`. -/
theorem certMap_mem_certSet {b : F} (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0) (P : AffinePt F b) :
    certMap P ∈ CertSet F b := by
  refine ⟨⟨P.1.1, rfl⟩, ⟨P.1.2, affinePt_y_ne_zero hb_no2 P, P.2⟩⟩

/-- Lawful `MulAction` of `Mu6Geom = Multiplicative (ZMod 2 × ZMod 3)` on `AffinePt F b`:
`(s, k) • (x, y) = (β^k * x, (-1)^s * y)`. -/
def mu6GeomAction {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0) :
    MulAction Mu6Geom (AffinePt F b) where
  smul g P :=
    let s := (Multiplicative.toAdd g).1.val
    let k := (Multiplicative.toAdd g).2.val
    ⟨(β ^ k * P.1.1, (-1 : F) ^ s * P.1.2), by
      have h3 := beta_cube_eq_one hβ
      have hsq : ((-1 : F) ^ s) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        have : (-1 : F) ^ 2 = 1 := by ring
        rw [this, one_pow]
      have hcb : (β ^ k) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
      calc
        ((-1 : F) ^ s * P.1.2) ^ 2 = ((-1 : F) ^ s) ^ 2 * P.1.2 ^ 2 := by ring
        _ = P.1.2 ^ 2 := by rw [hsq, one_mul]
        _ = P.1.1 ^ 3 + b := P.2
        _ = (β ^ k) ^ 3 * P.1.1 ^ 3 + b := by rw [hcb, one_mul]
        _ = (β ^ k * P.1.1) ^ 3 + b := by ring⟩
  one_smul P := by
    apply Subtype.ext
    apply Prod.ext
    · change β ^ 0 * P.1.1 = P.1.1
      ring
    · change (-1 : F) ^ 0 * P.1.2 = P.1.2
      ring
  mul_smul g₁ g₂ P := by
    apply Subtype.ext
    apply Prod.ext
    · change β ^ ((Multiplicative.toAdd (g₁ * g₂)).2.val) * P.1.1 =
          β ^ ((Multiplicative.toAdd g₁).2.val) * (β ^ ((Multiplicative.toAdd g₂).2.val) * P.1.1)
      rw [toAdd_mul, Prod.snd_add, ZMod.val_add, beta_pow_mod_three hβ, pow_add, mul_assoc]
    · change (-1 : F) ^ ((Multiplicative.toAdd (g₁ * g₂)).1.val) * P.1.2 =
          (-1 : F) ^ ((Multiplicative.toAdd g₁).1.val) *
            ((-1 : F) ^ ((Multiplicative.toAdd g₂).1.val) * P.1.2)
      rw [toAdd_mul, Prod.fst_add, ZMod.val_add, neg_one_pow_mod_two, pow_add, mul_assoc]

/-- Part (i) — Orbit invariance: `certMap (g • P) = certMap P` for every `g ∈ μ₆`. -/
theorem certMap_smul {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0)
    (g : Mu6Geom) (P : AffinePt F b) :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    certMap (g • P) = certMap P := by
  let _ : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  have h3 := beta_cube_eq_one hβ
  change (β ^ (Multiplicative.toAdd g).2.val * P.1.1) ^ 3 = P.1.1 ^ 3
  have hcb : (β ^ (Multiplicative.toAdd g).2.val) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  calc
    (β ^ (Multiplicative.toAdd g).2.val * P.1.1) ^ 3
        = (β ^ (Multiplicative.toAdd g).2.val) ^ 3 * P.1.1 ^ 3 := by ring
    _ = P.1.1 ^ 3 := by rw [hcb, one_mul]

/-- Freeness of the `μ₆` action on `AffinePt F b` when `char F ≠ 2, 3`, `b` non-square,
and no rational 2-torsion: `g • P = P → g = 1`. -/
theorem mu6Geom_free {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hb_nonsq : ∀ y : F, y ^ 2 ≠ b) (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0)
    {g : Mu6Geom} {P : AffinePt F b} :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    g • P = P → g = 1 := by
  let _ : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  intro hfix
  have hx0 : P.1.1 ≠ 0 := affinePt_x_ne_zero hb_nonsq P
  have hy0 : P.1.2 ≠ 0 := affinePt_y_ne_zero hb_no2 P
  have hpx : β ^ (Multiplicative.toAdd g).2.val * P.1.1 = P.1.1 :=
    congrArg (fun Q : AffinePt F b => Q.1.1) hfix
  have hpy : (-1 : F) ^ (Multiplicative.toAdd g).1.val * P.1.2 = P.1.2 :=
    congrArg (fun Q : AffinePt F b => Q.1.2) hfix
  have hbx : β ^ (Multiplicative.toAdd g).2.val = 1 := by
    have : (β ^ (Multiplicative.toAdd g).2.val - 1) * P.1.1 = 0 := by linear_combination hpx
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx0)
  have hsy : (-1 : F) ^ (Multiplicative.toAdd g).1.val = 1 := by
    have : ((-1 : F) ^ (Multiplicative.toAdd g).1.val - 1) * P.1.2 = 0 := by linear_combination hpy
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hy0)
  have hs0 : (Multiplicative.toAdd g).1 = 0 := by
    have hcases : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
    rcases hcases (Multiplicative.toAdd g).1 with hs | hs
    · exact hs
    · exfalso
      rw [hs] at hsy
      change (-1 : F) ^ 1 = 1 at hsy
      exact h2 (by linear_combination -hsy)
  have hk0 : (Multiplicative.toAdd g).2 = 0 := by
    have hcases : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hcases (Multiplicative.toAdd g).2 with hk | hk | hk
    · exact hk
    · exfalso
      rw [hk] at hbx
      change β ^ 1 = 1 at hbx
      exact beta_ne_one hβ h3 (by simpa using hbx)
    · exfalso
      rw [hk] at hbx
      change β ^ 2 = 1 at hbx
      exact beta_sq_ne_one hβ h3 hbx
  have hadd : Multiplicative.toAdd g = (0, 0) := Prod.ext hs0 hk0
  calc
    g = Multiplicative.ofAdd (Multiplicative.toAdd g) := (ofAdd_toAdd g).symm
    _ = Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 3)) := by rw [hadd]
    _ = 1 := rfl

/-! ### Part (ii): Orbit Injectivity (`x^3 = x'^3 ↔ same μ₆-orbit`) -/

/-- Part (ii) — Exact orbit-certificate equivalence: two affine points `P₁, P₂` on `E_b`
have equal `x^3`-certificates if and only if they lie in the same `μ₆`-orbit. -/
theorem same_orbit_iff_cert_eq {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0)
    (hb_nonsq : ∀ y : F, y ^ 2 ≠ b) (P₁ P₂ : AffinePt F b) :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    MulAction.orbitRel Mu6Geom (AffinePt F b) P₁ P₂ ↔ certMap P₁ = certMap P₂ := by
  let _ : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  constructor
  · rintro ⟨g, rfl⟩
    exact certMap_smul β hβ g P₂
  · intro hcert
    have hx2 : P₂.1.1 ≠ 0 := affinePt_x_ne_zero hb_nonsq P₂
    have hratio_cube : (P₁.1.1 / P₂.1.1) ^ 3 = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hx2)]
      exact hcert
    have hratio := (cube_eq_one_iff hβ (P₁.1.1 / P₂.1.1)).mp hratio_cube
    have hk_exists : ∃ k : ZMod 3, β ^ k.val * P₂.1.1 = P₁.1.1 := by
      rcases hratio with h1 | h2 | h3
      · refine ⟨0, ?_⟩
        change β ^ 0 * P₂.1.1 = P₁.1.1
        rw [div_eq_iff hx2] at h1
        linear_combination -h1
      · refine ⟨1, ?_⟩
        change β ^ 1 * P₂.1.1 = P₁.1.1
        rw [div_eq_iff hx2] at h2
        linear_combination -h2
      · refine ⟨2, ?_⟩
        change β ^ 2 * P₂.1.1 = P₁.1.1
        rw [div_eq_iff hx2] at h3
        linear_combination -h3
    have hy_sq : P₁.1.2 ^ 2 = P₂.1.2 ^ 2 := by
      rw [P₁.2, P₂.2]
      exact congrArg (· + b) hcert
    have hy_pm : P₁.1.2 = P₂.1.2 ∨ P₁.1.2 = -P₂.1.2 := by
      have hfac : (P₁.1.2 - P₂.1.2) * (P₁.1.2 + P₂.1.2) = 0 := by linear_combination hy_sq
      rcases mul_eq_zero.mp hfac with hm | hp
      · left; linear_combination hm
      · right; linear_combination hp
    have hs_exists : ∃ s : ZMod 2, (-1 : F) ^ s.val * P₂.1.2 = P₁.1.2 := by
      rcases hy_pm with hp | hm
      · refine ⟨0, ?_⟩
        change (-1 : F) ^ 0 * P₂.1.2 = P₁.1.2
        linear_combination -hp
      · refine ⟨1, ?_⟩
        change (-1 : F) ^ 1 * P₂.1.2 = P₁.1.2
        linear_combination -hm
    obtain ⟨k, hk⟩ := hk_exists
    obtain ⟨s, hs⟩ := hs_exists
    refine ⟨Multiplicative.ofAdd (s, k), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hk
    · exact hs

/-! ### Part (iii): Surjectivity, Explicit Bijection, & Exact 6-Point Fiber Lift -/

/-- Well-defined map from `μ₆`-orbits of `AffinePt F b` to `CertSet F b`. -/
def certQuot {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0) (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0) :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    MulAction.orbitRel.Quotient Mu6Geom (AffinePt F b) → CertSet F b :=
  letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  Quotient.lift (fun P => ⟨certMap P, certMap_mem_certSet hb_no2 P⟩) (by
    intro P₁ P₂ hrel
    apply Subtype.ext
    rcases hrel with ⟨g, rfl⟩
    exact certMap_smul β hβ g P₂)

/-- `certQuot` is injective (from Part ii). -/
theorem certQuot_injective {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0)
    (hb_nonsq : ∀ y : F, y ^ 2 ≠ b) (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0) :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    Function.Injective (certQuot β hβ hb_no2) := by
  let _ : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun P₁ P₂ h => ?_) hq
  apply Quotient.sound
  have hcert : certMap P₁ = certMap P₂ := congrArg Subtype.val h
  exact (same_orbit_iff_cert_eq β hβ hb_nonsq P₁ P₂).mpr hcert

/-- `certQuot` is surjective onto `CertSet F b` (every cube `u` with `u + b` a nonzero square
lifts to an affine point `(x, y)` on `E_b`). -/
theorem certQuot_surjective {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0)
    (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0) :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    Function.Surjective (certQuot β hβ hb_no2) := by
  let _ : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  rintro ⟨u, ⟨x, hx⟩, ⟨y, _, hy⟩⟩
  let P : AffinePt F b := ⟨(x, y), by rw [hx]; exact hy⟩
  refine ⟨Quotient.mk'' P, ?_⟩
  apply Subtype.ext
  exact hx

/-- Master bijection (Part iii): `μ₆`-orbits of affine points of `E_b` are in exact bijection
with `CertSet F b = { u ∈ F | IsCube u ∧ IsNonzeroSquare (u + b) }`. -/
noncomputable def certOrbitEquiv {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0)
    (hb_nonsq : ∀ y : F, y ^ 2 ≠ b) (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0) :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    MulAction.orbitRel.Quotient Mu6Geom (AffinePt F b) ≃ CertSet F b :=
  letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  Equiv.ofBijective (certQuot β hβ hb_no2)
    ⟨certQuot_injective β hβ hb_nonsq hb_no2, certQuot_surjective β hβ hb_no2⟩

/-- Every `u ∈ CertSet F b` lifts to a single `μ₆`-orbit whose preimage fiber has exact
cardinality `6` (the 6 distinct points `(β^k x, ±y)`). -/
theorem cert_fiber_card_eq_six {b : F} (β : F) (hβ : β ^ 2 + β + 1 = 0)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hb_nonsq : ∀ y : F, y ^ 2 ≠ b) (hb_no2 : ∀ x : F, x ^ 3 + b ≠ 0)
    (u : CertSet F b) :
    letI : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
    ∃ P₀ : AffinePt F b,
      { P : AffinePt F b | certMap P = u.1 } = MulAction.orbit Mu6Geom P₀ ∧
      Nat.card { P : AffinePt F b | certMap P = u.1 } = 6 := by
  let _ : MulAction Mu6Geom (AffinePt F b) := mu6GeomAction β hβ
  rcases u with ⟨u, ⟨x, hx⟩, ⟨y, _, hy⟩⟩
  let P₀ : AffinePt F b := ⟨(x, y), by rw [hx]; exact hy⟩
  have hfiber : { P : AffinePt F b | certMap P = u } = MulAction.orbit Mu6Geom P₀ := by
    ext P
    simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
    constructor
    · intro hP
      have hrel := (same_orbit_iff_cert_eq β hβ hb_nonsq P P₀).mpr (by rw [hP, ← hx]; rfl)
      exact hrel
    · rintro ⟨g, rfl⟩
      rw [certMap_smul β hβ g P₀]
      exact hx
  refine ⟨P₀, hfiber, ?_⟩
  rw [hfiber]
  have hbij : Function.Bijective (fun g : Mu6Geom => (⟨g • P₀, ⟨g, rfl⟩⟩ : MulAction.orbit Mu6Geom P₀)) := by
    constructor
    · intro g₁ g₂ h
      have hsmul : g₁ • P₀ = g₂ • P₀ := congrArg Subtype.val h
      have hfix : (g₂⁻¹ * g₁) • P₀ = P₀ := by
        rw [mul_smul, hsmul, inv_smul_smul]
      have h1 : g₂⁻¹ * g₁ = 1 := mu6Geom_free β hβ h2 h3 hb_nonsq hb_no2 hfix
      calc
        g₁ = g₂ * (g₂⁻¹ * g₁) := by group
        _ = g₂ * 1 := by rw [h1]
        _ = g₂ := mul_one g₂
    · rintro ⟨Q, ⟨g, rfl⟩⟩
      exact ⟨g, rfl⟩
  have hcard6 : Nat.card Mu6Geom = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), hcard6]

end FieldCertificate

/-! ### Part (iv): Finite-Field Count `|U| = (r - 1) / 6` & Euler Cubic/Quadratic Criteria -/

section FiniteFieldCountAndEuler

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- General Euler `d`-th power residue criterion in `(ZMod p)ˣ` for any `d ∣ (p - 1)`:
`u ≠ 0` is a `d`-th power in `ZMod p` iff `u ^ ((p - 1) / d) = 1`. -/
theorem exists_pow_eq_iff_euler {d : ℕ} (hd : d ∣ p - 1) {u : ZMod p} (hu : u ≠ 0) :
    (∃ x : ZMod p, x ^ d = u) ↔ u ^ ((p - 1) / d) = 1 := by
  have hp : Nat.Prime p := Fact.out
  have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hdmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hd
  have hq_pos : 0 < (p - 1) / d := by
    by_contra h0
    push Not at h0
    have hz : (p - 1) / d = 0 := Nat.eq_zero_of_le_zero h0
    rw [hz, mul_zero] at hdmul
    omega
  constructor
  · rintro ⟨x, rfl⟩
    have hx0 : x ≠ 0 := by
      intro hx
      have hdpos : 0 < d := by
        by_contra hd0
        push Not at hd0
        have : d = 0 := Nat.eq_zero_of_le_zero hd0
        rw [this, zero_mul] at hdmul
        omega
      rw [hx, zero_pow (Nat.ne_of_gt hdpos)] at hu
      exact hu rfl
    rw [← pow_mul, hdmul]
    exact ZMod.pow_card_sub_one_eq_one hx0
  · intro heuler
    let uUnit : (ZMod p)ˣ := Units.mk0 u hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    have hmem : uUnit ∈ Subgroup.zpowers g := hg uUnit
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    -- Convert zpow to npow via `k % (p - 1)`
    have hpow_u : g ^ (k % ((p - 1 : ℕ) : ℤ)).toNat = uUnit := by
      have hnonneg : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by omega)
      have hmod_zpow : g ^ (k % ((p - 1 : ℕ) : ℤ)) = g ^ k := by
        have hdiv : ((p - 1 : ℕ) : ℤ) * (k / ((p - 1 : ℕ) : ℤ)) + k % ((p - 1 : ℕ) : ℤ) = k :=
          Int.mul_ediv_add_emod k ((p - 1 : ℕ) : ℤ)
        have hgp : g ^ ((p - 1 : ℕ) : ℤ) = 1 := by
          rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
        calc
          g ^ (k % ((p - 1 : ℕ) : ℤ))
              = 1 * g ^ (k % ((p - 1 : ℕ) : ℤ)) := (one_mul _).symm
          _ = (g ^ ((p - 1 : ℕ) : ℤ)) ^ (k / ((p - 1 : ℕ) : ℤ)) *
                g ^ (k % ((p - 1 : ℕ) : ℤ)) := by
                rw [hgp, one_zpow]
          _ = g ^ (((p - 1 : ℕ) : ℤ) * (k / ((p - 1 : ℕ) : ℤ)) + k % ((p - 1 : ℕ) : ℤ)) := by
                rw [← zpow_mul, ← zpow_add]
          _ = g ^ k := by rw [hdiv]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, hmod_zpow, hk]
    set n : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
    have hg_pow : g ^ (n * ((p - 1) / d)) = 1 := by
      rw [pow_mul, hpow_u]
      apply Units.ext
      simpa [uUnit] using heuler
    have hdvd_ord : (p - 1) ∣ n * ((p - 1) / d) := by
      have h0 : orderOf g ∣ n * ((p - 1) / d) := orderOf_dvd_of_pow_eq_one hg_pow
      rwa [hord] at h0
    have hd_dvd_n : d ∣ n := by
      have hdvd' : d * ((p - 1) / d) ∣ n * ((p - 1) / d) := by rwa [hdmul]
      exact (Nat.mul_dvd_mul_iff_right hq_pos).mp hdvd'
    obtain ⟨m, hm⟩ := hd_dvd_n
    refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    have hunit_eq : (g ^ m) ^ d = uUnit := by
      rw [← pow_mul, mul_comm, ← hm, hpow_u]
    simpa [uUnit] using congrArg Units.val hunit_eq

/-- Cubic + quadratic residue membership test for `CertSet (ZMod p) b`:
for `p ≡ 1 (mod 6)` prime and `b` a non-square, `u ∈ U` iff `u ≠ 0`, `u + b ≠ 0`,
`u ^ ((p - 1) / 3) = 1` (1 cubic-residue check), and `(u + b) ^ ((p - 1) / 2) = 1`
(1 quadratic-residue check). -/
theorem mem_certSet_iff_euler_criteria (hp6 : p % 6 = 1) {b : ZMod p}
    (hb_nonsq : ∀ y : ZMod p, y ^ 2 ≠ b) (u : ZMod p) :
    u ∈ CertSet (ZMod p) b ↔
      u ≠ 0 ∧ u + b ≠ 0 ∧ u ^ ((p - 1) / 3) = 1 ∧ (u + b) ^ ((p - 1) / 2) = 1 := by
  have hd3 : 3 ∣ p - 1 := by omega
  have hd2 : 2 ∣ p - 1 := by omega
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy0, hy⟩⟩
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hy
      exact hb_nonsq y hy
    have hub0 : u + b ≠ 0 := by
      rw [← hy]
      exact pow_ne_zero 2 hy0
    exact ⟨hu0, hub0,
      (exists_pow_eq_iff_euler hd3 hu0).mp ⟨x, hx⟩,
      (exists_pow_eq_iff_euler hd2 hub0).mp ⟨y, hy⟩⟩
  · rintro ⟨hu0, hub0, hcub, hquad⟩
    have hcube : ∃ x : ZMod p, x ^ 3 = u := (exists_pow_eq_iff_euler hd3 hu0).mpr hcub
    have hsq : ∃ y : ZMod p, y ^ 2 = u + b := (exists_pow_eq_iff_euler hd2 hub0).mpr hquad
    rcases hsq with ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro hyz
      rw [hyz] at hy
      exact hub0 (by linear_combination -hy)
    exact ⟨hcube, ⟨y, hy0, hy⟩⟩

/-- Part (iv) — Exact count corollary over `ZMod p` (`p > 3` prime):
if `#E(F_p) = r` (so `Fintype.card (AffinePt (ZMod p) b) + 1 = r`), `β^2 + β + 1 = 0`,
`b` non-square, and no rational 2-torsion, then:
1. `6 * Nat.card (CertSet (ZMod p) b) = r - 1`,
2. `Nat.card (CertSet (ZMod p) b) = (r - 1) / 6`,
3. `Nat.card (CertSet (ZMod p) b) + 1 = (r + 5) / 6` (matching the Burnside total orbit count). -/
theorem certSet_card_eq (hp3 : 3 < p) {b β : ZMod p} (hβ : β ^ 2 + β + 1 = 0)
    (hb_nonsq : ∀ y : ZMod p, y ^ 2 ≠ b) (hb_no2 : ∀ x : ZMod p, x ^ 3 + b ≠ 0)
    {r : ℕ} (hr : Nat.card (AffinePt (ZMod p) b) + 1 = r) :
    6 * Nat.card (CertSet (ZMod p) b) = r - 1 ∧
      Nat.card (CertSet (ZMod p) b) = (r - 1) / 6 ∧
      Nat.card (CertSet (ZMod p) b) + 1 = (r + 5) / 6 := by
  let _ : MulAction Mu6Geom (AffinePt (ZMod p) b) := mu6GeomAction β hβ
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have : Finite (AffinePt (ZMod p) b) := by
    unfold AffinePt
    infer_instance
  let _ : Fintype (AffinePt (ZMod p) b) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient Mu6Geom (AffinePt (ZMod p) b)) :=
    Fintype.ofFinite _
  let _ : ∀ g : Mu6Geom, Fintype (MulAction.fixedBy (AffinePt (ZMod p) b) g) :=
    fun _ => Fintype.ofFinite _
  have hburn :
      (∑ g : Mu6Geom, Fintype.card (MulAction.fixedBy (AffinePt (ZMod p) b) g)) =
        Fintype.card (MulAction.orbitRel.Quotient Mu6Geom (AffinePt (ZMod p) b)) *
          Fintype.card Mu6Geom :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Mu6Geom (AffinePt (ZMod p) b)
  have hsum :
      (∑ g : Mu6Geom, Fintype.card (MulAction.fixedBy (AffinePt (ZMod p) b) g)) =
        Nat.card (AffinePt (ZMod p) b) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Mu6Geom))]
    have h1 : Fintype.card (MulAction.fixedBy (AffinePt (ZMod p) b) (1 : Mu6Geom)) =
        Nat.card (AffinePt (ZMod p) b) := by
      have hset : MulAction.fixedBy (AffinePt (ZMod p) b) (1 : Mu6Geom) = Set.univ := by
        ext P; simp
      rw [← Nat.card_eq_fintype_card, hset]
      simp
    have h0 :
        (∑ g ∈ Finset.univ.erase (1 : Mu6Geom),
          Fintype.card (MulAction.fixedBy (AffinePt (ZMod p) b) g)) = 0 := by
      apply Finset.sum_eq_zero
      intro g hg
      have hg1 : g ≠ 1 := Finset.ne_of_mem_erase hg
      have hempty : MulAction.fixedBy (AffinePt (ZMod p) b) g = ∅ := by
        ext P
        simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
        intro hfix
        exact hg1 (mu6Geom_free β hβ h2 h3 hb_nonsq hb_no2 hfix)
      rw [← Nat.card_eq_fintype_card, hempty]
      simp
    rw [h1, h0, add_zero]
  have hcard6 : Fintype.card Mu6Geom = 6 := by decide
  have hequiv :
      Nat.card (CertSet (ZMod p) b) =
        Fintype.card (MulAction.orbitRel.Quotient Mu6Geom (AffinePt (ZMod p) b)) := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (certOrbitEquiv β hβ hb_nonsq hb_no2)).symm
  have hmul : 6 * Nat.card (CertSet (ZMod p) b) = r - 1 := by
    rw [hcard6, hsum] at hburn
    rw [hequiv]
    omega
  refine ⟨hmul, ?_, ?_⟩
  · omega
  · omega

end FiniteFieldCountAndEuler

end ECDLP.R899J0
