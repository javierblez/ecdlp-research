import Mathlib

/-!
# RFC 9380 Constant-Time Hash-to-Curve onto `j = 0` Curves:
# Simplified SWU, SVDW, Universal Wahby-Boneh 3-Isogeny, & Brier et al. Uniformity

Standalone Lean 4 + Mathlib formalization of constant-time hash-to-curve algorithms targeting
`j = 0` elliptic curves `E : y^2 = x^3 + b` (including `secp256k1` and `BLS12-381`):

1. **Finite-Field Quadratic-Residue Transfer (any finite field `F`, including `F_p` and `F_{p^n}`)**:
   - `finiteField_mul_isSquare_of_not_isSquare`: product of two non-squares in any finite field is a square.
   - `sswu_square_guarantee`: for non-square `Z`, `y2 = (Z u^2)^3 y1` implies `IsSquare y1 ∨ IsSquare y2`.
   - `svdw_three_product_square_guarantee`: `y1 * y2 * y3 = s^2` implies `IsSquare y1 ∨ IsSquare y2 ∨ IsSquare y3`.
   - Sign normalization `(-y)^2 = y^2`.
2. **Simplified Shallue-van de Woestijne-Ulas (`SSWU`, RFC 9380 §6.6.2)**:
   - Exact universal cubic ratio `g(x2) = t^3 * g(x1)` over ANY field `[Field F]`.
   - Even symmetry `x1(-u) = x1(u)` and `x2(-u) = x2(u)`.
   - Total existence on `E' : y^2 = x^3 + A x + B` for ALL `u : F` over any finite field `F`.
3. **Shallue-van de Woestijne (`SVDW`, ANTS 2006 / RFC 9380 §6.6.1) on `j = 0` (`y^2 = x^3 + b`)**:
   - Denominator-free universal commutative-ring identity
     `(Z D - (Z^3 + b))^3 + b D^3 = -(Z^3 + b) (x1^3 + b) (x2^3 + b)` for `Z = -(x1 + x2)`, `D = x1^2 + x1 x2 + x2^2`.
   - Exact RFC 9380 `j = 0` square factorization `g(x1) g(x2) g(x3) = S^2` over any field (`char ≠ 2, 3`).
   - Total existence of a valid curve point among `{x1, x2, x3}` over any finite field `F` (`2 ≠ 0, 3 ≠ 0`).
4. **Universal Wahby-Boneh / Vélu `3`-Isogeny onto `j = 0` (`E'_c → E_{b = c^3/4}`, incl. `secp256k1`)**:
   - General rational isogeny curve-transport theorem `E' → E_{j=0}`.
   - Exact `3`-division polynomial root `ψ_3(3c) = 0` for `E'_c : y^2 = x^3 - 30 c^2 x + 253 b` (`c^3 = 4b`).
   - Exact `729`-cancelled polynomial identity and rational curve transport `(X_j0, Y_j0) ∈ E : Y^2 = X^3 + b`
     (specializing verbatim to RFC 9380 Appendix E.2 `secp256k1`, where `b = 7`, `B = 253 * 7 = 1771`).
   - Negation equivariance `φ(x, -y) = (X, -Y)` and end-to-end `SSWU + 3-isogeny` landing on `E : Y^2 = X^3 + b`.
5. **Brier-Coron-Icart-Madore-Randriam-Tibouchi (CRYPTO 2010 / RFC 9380 §5) Uniformity & Fiber Bounds**:
   - Exact `L2` variance identity `∑ (μ(g) - 1/|G|)^2 = ∑ μ(g)^2 - 1/|G|` in `ℚ`.
   - Exact Cauchy-Schwarz `L1`-to-`L2` TVD bound `(∑ |μ(g) - 1/|G||)^2 ≤ |G| * ∑ (μ(g) - 1/|G|)^2`.
   - Bounded-fiber collision bound: if every fiber `|f⁻¹(g)| ≤ B`, then `∑ (|f⁻¹(g)| / |U|)^2 ≤ B / |U|`.
   - Additive convolution uniformity preservation for two-map hashing `H(u1, u2) = f(u1) + f(u2)`.

Zero `sorry`, zero custom axioms, strictly core axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace HashToCurveJ0

/-! ## Section 1: Finite-Field Quadratic-Residue Transfer (any finite field `F`) -/

/-- Over any finite field `F`, the product of two non-squares is a square (proved from cyclicity
    of `Fˣ`, holding over `F_p` and all extension fields `F_{p^n}`). -/
theorem finiteField_mul_isSquare_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    {a b : F} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ ⟨0, by ring⟩)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ ⟨0, by ring⟩)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨ka, hka⟩ := hg (Units.mk0 a ha0)
  obtain ⟨kb, hkb⟩ := hg (Units.mk0 b hb0)
  dsimp only at hka hkb
  have hka_odd : Odd ka := by
    rcases Int.even_or_odd ka with ⟨m, hm⟩ | hodd
    · exfalso
      apply ha
      refine ⟨((g ^ m : Fˣ) : F), ?_⟩
      have h1 : (Units.mk0 a ha0 : Fˣ) = g ^ m * g ^ m := by
        rw [← hka, hm, zpow_add]
      exact congrArg (fun u : Fˣ => (u : F)) h1
    · exact hodd
  have hkb_odd : Odd kb := by
    rcases Int.even_or_odd kb with ⟨m, hm⟩ | hodd
    · exfalso
      apply hb
      refine ⟨((g ^ m : Fˣ) : F), ?_⟩
      have h1 : (Units.mk0 b hb0 : Fˣ) = g ^ m * g ^ m := by
        rw [← hkb, hm, zpow_add]
      exact congrArg (fun u : Fˣ => (u : F)) h1
    · exact hodd
  rcases hka_odd with ⟨ma, hma⟩
  rcases hkb_odd with ⟨mb, hmb⟩
  refine ⟨((g ^ (ma + mb + 1) : Fˣ) : F), ?_⟩
  have hsum : ka + kb = (ma + mb + 1) + (ma + mb + 1) := by omega
  have hprod : Units.mk0 a ha0 * Units.mk0 b hb0 = g ^ (ma + mb + 1) * g ^ (ma + mb + 1) := by
    rw [← hka, ← hkb, ← zpow_add, hsum, zpow_add]
  have hval := congrArg (fun u : Fˣ => (u : F)) hprod
  simpa using hval

/-- **Two-Candidate SSWU Square Guarantee**: over any finite field `F`, if `Z` is a non-square
    and `y2 = (Z * u^2)^3 * y1`, then at least one of `y1, y2` is a square in `F`. -/
theorem sswu_square_guarantee {F : Type*} [Field F] [Fintype F]
    (Z u y1 y2 : F) (hZ : ¬ IsSquare Z) (hrel : y2 = (Z * u ^ 2) ^ 3 * y1) :
    IsSquare y1 ∨ IsSquare y2 := by
  by_cases hy1 : IsSquare y1
  · exact Or.inl hy1
  · right
    rcases finiteField_mul_isSquare_of_not_isSquare hZ hy1 with ⟨w, hw⟩
    refine ⟨Z * u ^ 3 * w, ?_⟩
    calc
      y2 = (Z * u ^ 2) ^ 3 * y1 := hrel
      _ = (Z * u ^ 3) ^ 2 * (Z * y1) := by ring
      _ = (Z * u ^ 3) ^ 2 * (w * w) := by rw [hw]
      _ = (Z * u ^ 3 * w) * (Z * u ^ 3 * w) := by ring

/-- **Three-Candidate SVDW Square Guarantee**: over any finite field `F`, if
    `y1 * y2 * y3 = s^2`, then at least one of `y1, y2, y3` is a square in `F`. -/
theorem svdw_three_product_square_guarantee {F : Type*} [Field F] [Fintype F]
    (y1 y2 y3 s : F) (hprod : y1 * y2 * y3 = s ^ 2) :
    IsSquare y1 ∨ IsSquare y2 ∨ IsSquare y3 := by
  by_cases h1 : IsSquare y1
  · exact Or.inl h1
  · by_cases h2 : IsSquare y2
    · exact Or.inr (Or.inl h2)
    · right; right
      rcases finiteField_mul_isSquare_of_not_isSquare h1 h2 with ⟨w, hw⟩
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, mul_zero] at hw
        rcases mul_eq_zero.mp hw with hy1 | hy2
        · exact h1 (hy1 ▸ ⟨0, by ring⟩)
        · exact h2 (hy2 ▸ ⟨0, by ring⟩)
      refine ⟨s / w, ?_⟩
      have hw2 : w * w ≠ 0 := mul_ne_zero hw0 hw0
      rw [hw] at hprod
      have hy3 : y3 = s ^ 2 / (w * w) := eq_div_of_mul_eq hw2 (by rw [mul_comm]; exact hprod)
      rw [hy3]
      field_simp [hw0]

/-- Curve `y`-coordinate sign normalization preserves `y^2`. -/
theorem y_sign_neg_sq {F : Type*} [CommRing F] (y : F) : (-y) ^ 2 = y ^ 2 := by ring

/-! ## Section 2: Simplified SWU (`RFC 9380 §6.6.2`) over Arbitrary Fields & Finite Fields -/

/-- Short-Weierstrass right-hand side `g(A, B, x) = x^3 + A x + B`. -/
def swRHS {F : Type*} [CommRing F] (A B x : F) : F := x ^ 3 + A * x + B

/-- SSWU generic first candidate `x1(u) = (-B / A) * (1 + ((Z u^2)^2 + Z u^2)⁻¹)`. -/
def sswuX1 {F : Type*} [Field F] (A B Z u : F) : F :=
  (-B / A) * (1 + ((Z * u ^ 2) ^ 2 + Z * u ^ 2)⁻¹)

/-- SSWU generic second candidate `x2(u) = (Z u^2) * x1(u)`. -/
def sswuX2 {F : Type*} [Field F] (A B Z u : F) : F :=
  (Z * u ^ 2) * sswuX1 A B Z u

/-- **SSWU Universal Cubic Ratio Identity (RFC 9380 §6.6.2)**:
    over ANY field `F` with `A ≠ 0` and `t^2 + t ≠ 0` (`t = Z u^2`),
    `g(x2) = t^3 * g(x1)` identically. -/
theorem sswu_exact_cubic_ratio {F : Type*} [Field F]
    (A B Z u : F) (hA : A ≠ 0) (hd : (Z * u ^ 2) ^ 2 + Z * u ^ 2 ≠ 0) :
    swRHS A B (sswuX2 A B Z u) = (Z * u ^ 2) ^ 3 * swRHS A B (sswuX1 A B Z u) := by
  unfold swRHS sswuX2 sswuX1
  set t := Z * u ^ 2
  set d := t ^ 2 + t
  have hd' : d ≠ 0 := hd
  have h1 : (-B / A) * (1 + d⁻¹) = (-B * (d + 1)) / (A * d) := by
    field_simp [hA, hd']
  rw [h1]
  have hAd : A * d ≠ 0 := mul_ne_zero hA hd'
  field_simp [hA, hd', hAd]
  dsimp only [d]
  ring

/-- SSWU candidates are even functions of `u`: `x_i(-u) = x_i(u)`. -/
theorem sswu_even_symmetry {F : Type*} [Field F] (A B Z u : F) :
    sswuX1 A B Z (-u) = sswuX1 A B Z u ∧ sswuX2 A B Z (-u) = sswuX2 A B Z u := by
  simp [sswuX2, sswuX1]

/-- **SSWU Total Curve Existence on `E' : y^2 = x^3 + A x + B` over any finite field `F`**:
    whenever `A ≠ 0`, `Z` is non-square, and the RFC 9380 fallback `g(B / (Z A))` is a square,
    for EVERY `u : F` (both generic `t^2 + t ≠ 0` and exceptional `t^2 + t = 0`), there
    exists an affine point `(x, y)` on `E'` produced by Simplified SWU. -/
theorem sswu_finiteField_always_hits_curve {F : Type*} [Field F] [Fintype F]
    (A B Z : F) (hA : A ≠ 0) (hZ : ¬ IsSquare Z)
    (hfb : IsSquare (swRHS A B (B / (Z * A)))) (u : F) :
    ∃ x y : F, y ^ 2 = swRHS A B x ∧
      (x = sswuX1 A B Z u ∨ x = sswuX2 A B Z u ∨ x = B / (Z * A)) := by
  by_cases hd : (Z * u ^ 2) ^ 2 + Z * u ^ 2 = 0
  · rcases hfb with ⟨y, hy⟩
    refine ⟨B / (Z * A), y, ?_, Or.inr (Or.inr rfl)⟩
    rw [hy]; ring
  · have hrat := sswu_exact_cubic_ratio A B Z u hA hd
    rcases sswu_square_guarantee Z u (swRHS A B (sswuX1 A B Z u))
        (swRHS A B (sswuX2 A B Z u)) hZ hrat with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨sswuX1 A B Z u, y, ?_, Or.inl rfl⟩
      rw [hy]; ring
    · refine ⟨sswuX2 A B Z u, y, ?_, Or.inr (Or.inl rfl)⟩
      rw [hy]; ring

/-! ## Section 3: Shallue-van de Woestijne (`SVDW`, RFC 9380 §6.6.1) on `j = 0` (`y^2 = x^3 + b`) -/

/-- `j = 0` curve right-hand side `g0(b, x) = x^3 + b`. -/
def j0RHS {F : Type*} [CommRing F] (b x : F) : F := x ^ 3 + b

/-- **Universal Denominator-Free SVDW Ring Identity for `j = 0`**:
    over ANY commutative ring `R`, setting `Z = -(x1 + x2)` and `D = x1^2 + x1 x2 + x2^2`,
    `(Z D - (Z^3 + b))^3 + b D^3 = -(Z^3 + b) (x1^3 + b) (x2^3 + b)`. -/
theorem svdw_j0_universal_ring_identity {R : Type*} [CommRing R] (x1 x2 b : R) :
    let Z := -(x1 + x2)
    let D := x1 ^ 2 + x1 * x2 + x2 ^ 2
    (Z * D - (Z ^ 3 + b)) ^ 3 + b * D ^ 3 = -(Z ^ 3 + b) * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
  dsimp only
  ring

/-- **Field-Form SVDW Cubic Product Identity for `j = 0`**:
    over any field `F` with `D = x1^2 + x1 x2 + x2^2 ≠ 0`, `Z = -(x1 + x2)`, and
    `x3 = Z - (Z^3 + b) / D`, we have `g0(x3) * D^3 = -(Z^3 + b) * g0(x1) * g0(x2)`. -/
theorem svdw_j0_field_cubic_product {F : Type*} [Field F] (x1 x2 b : F)
    (hD : x1 ^ 2 + x1 * x2 + x2 ^ 2 ≠ 0) :
    let Z := -(x1 + x2)
    let D := x1 ^ 2 + x1 * x2 + x2 ^ 2
    let x3 := Z - (Z ^ 3 + b) / D
    j0RHS b x3 * D ^ 3 = -(Z ^ 3 + b) * j0RHS b x1 * j0RHS b x2 := by
  dsimp only
  unfold j0RHS
  set Z := -(x1 + x2)
  set D := x1 ^ 2 + x1 * x2 + x2 ^ 2
  have hring := svdw_j0_universal_ring_identity x1 x2 b
  dsimp only at hring
  have hrew : ((Z - (Z ^ 3 + b) / D) ^ 3 + b) * D ^ 3 =
      (Z * D - (Z ^ 3 + b)) ^ 3 + b * D ^ 3 := by
    field_simp [hD]
  rw [hrew]
  exact hring

/-- RFC 9380 §6.6.1 SVDW candidates (`A = 0`) given `Z`, `c3` (`c3^2 = -3 Z^2 (Z^3 + b)`), and `u`. -/
def svdwX1 {F : Type*} [Field F] (b Z c3 u : F) : F :=
  -Z / 2 - u * c3 / (1 + u ^ 2 * (Z ^ 3 + b))

def svdwX2 {F : Type*} [Field F] (b Z c3 u : F) : F :=
  -Z / 2 + u * c3 / (1 + u ^ 2 * (Z ^ 3 + b))

def svdwX3 {F : Type*} [Field F] (b Z u : F) : F :=
  let c1 := Z ^ 3 + b
  let t := u ^ 2 * c1
  Z - (4 * c1 / (3 * Z ^ 2)) * ((1 + t) / (1 - t)) ^ 2

/-- **RFC 9380 `j = 0` SVDW Exact Denominator & Sum Identities**:
    `x1 + x2 = -Z` and `x1^2 + x1 x2 + x2^2 = (3 Z^2 / 4) * ((1 - t)/(1 + t))^2`. -/
theorem svdw_rfc9380_j0_sum_and_denom {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (b Z c3 u : F)
    (hc3 : c3 ^ 2 = -3 * Z ^ 2 * (Z ^ 3 + b))
    (hp : 1 + u ^ 2 * (Z ^ 3 + b) ≠ 0) :
    let x1 := svdwX1 b Z c3 u
    let x2 := svdwX2 b Z c3 u
    let t := u ^ 2 * (Z ^ 3 + b)
    x1 + x2 = -Z ∧ x1 ^ 2 + x1 * x2 + x2 ^ 2 = (3 * Z ^ 2 / 4) * ((1 - t) / (1 + t)) ^ 2 := by
  dsimp only
  unfold svdwX1 svdwX2
  set c1 := Z ^ 3 + b
  set t := u ^ 2 * c1
  set w := u * c3 / (1 + t)
  constructor
  · field_simp [h2]; ring
  · have h4 : (4 : F) ≠ 0 := by
      intro h; apply h2
      have : (2 : F) * 2 = 0 := by linear_combination h
      exact mul_self_eq_zero.mp this
    have hquad : (-Z / 2 - w) ^ 2 + (-Z / 2 - w) * (-Z / 2 + w) + (-Z / 2 + w) ^ 2 =
        3 * Z ^ 2 / 4 + w ^ 2 := by
      field_simp [h2, h4]; ring
    rw [hquad]
    have hw2 : w ^ 2 = -3 * Z ^ 2 * t / (1 + t) ^ 2 := by
      dsimp only [w, t, c1]
      rw [div_pow, mul_pow, hc3]
      ring
    rw [hw2]
    field_simp [h4, hp]
    ring

/-- **RFC 9380 `j = 0` SVDW Exact Square Product Identity**:
    `g0(x1) * g0(x2) * g0(x3) = S^2` for the explicit rational witness
    `S = (8 c3 (1 + t)^3 / (9 Z^4 (1 - t)^3)) * g0(x1) * g0(x2)`. -/
theorem svdw_rfc9380_j0_exact_square {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (b Z c3 u : F) (hZ : Z ≠ 0)
    (hc3 : c3 ^ 2 = -3 * Z ^ 2 * (Z ^ 3 + b))
    (hp : 1 + u ^ 2 * (Z ^ 3 + b) ≠ 0)
    (hm : 1 - u ^ 2 * (Z ^ 3 + b) ≠ 0) :
    let x1 := svdwX1 b Z c3 u
    let x2 := svdwX2 b Z c3 u
    let x3 := svdwX3 b Z u
    let t := u ^ 2 * (Z ^ 3 + b)
    let S := (8 * c3 * (1 + t) ^ 3 / (9 * Z ^ 4 * (1 - t) ^ 3)) * j0RHS b x1 * j0RHS b x2
    j0RHS b x1 * j0RHS b x2 * j0RHS b x3 = S ^ 2 := by
  dsimp only
  set x1 := svdwX1 b Z c3 u
  set x2 := svdwX2 b Z c3 u
  set x3 := svdwX3 b Z u
  set c1 := Z ^ 3 + b
  set t := u ^ 2 * c1
  have ⟨hsum, hden⟩ := svdw_rfc9380_j0_sum_and_denom h2 b Z c3 u hc3 hp
  have h4 : (4 : F) ≠ 0 := by
    intro h; apply h2
    have : (2 : F) * 2 = 0 := by linear_combination h
    exact mul_self_eq_zero.mp this
  have h9 : (9 : F) ≠ 0 := by
    intro h; apply h3
    have : (3 : F) * 3 = 0 := by linear_combination h
    exact mul_self_eq_zero.mp this
  set D := x1 ^ 2 + x1 * x2 + x2 ^ 2
  have hDne : D ≠ 0 := by
    rw [hden]
    apply mul_ne_zero
    · exact div_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hZ)) h4
    · exact pow_ne_zero 2 (div_ne_zero hm hp)
  have hZeq : -(x1 + x2) = Z := by rw [hsum, neg_neg]
  have hx3eq : x3 = Z - c1 / D := by
    dsimp only [x3, svdwX3, c1, t]
    rw [hden]
    field_simp [h3, h4, hZ, hp, hm]
  have hprod := svdw_j0_field_cubic_product x1 x2 b hDne
  dsimp only at hprod
  rw [hZeq] at hprod
  rw [← hx3eq] at hprod
  have hgx3 : j0RHS b x3 = -c1 * j0RHS b x1 * j0RHS b x2 / D ^ 3 :=
    eq_div_of_mul_eq (pow_ne_zero 3 hDne) hprod
  have hcoeff : -c1 / D ^ 3 = (8 * c3 * (1 + t) ^ 3 / (9 * Z ^ 4 * (1 - t) ^ 3)) ^ 2 := by
    have hD_eq : D = (3 * Z ^ 2 * (1 - t) ^ 2) / (4 * (1 + t) ^ 2) := by
      have hden' : D = 3 * Z ^ 2 / 4 * ((1 - t) / (1 + t)) ^ 2 := hden
      rw [hden', div_pow]
      field_simp [h4, hp]
    have hD3 : D ^ 3 = (27 * Z ^ 6 * (1 - t) ^ 6) / (64 * (1 + t) ^ 6) := by
      rw [hD_eq, div_pow]
      congr 1 <;> ring
    have hrhs : (8 * c3 * (1 + t) ^ 3 / (9 * Z ^ 4 * (1 - t) ^ 3)) ^ 2 =
        (64 * c3 ^ 2 * (1 + t) ^ 6) / (81 * Z ^ 8 * (1 - t) ^ 6) := by
      rw [div_pow]
      congr 1 <;> ring
    rw [hD3, hrhs, hc3]
    have h81 : (81 : F) ≠ 0 := by
      have : (81 : F) = 9 * 9 := by norm_num
      rw [this]; exact mul_ne_zero h9 h9
    have h27 : (27 : F) ≠ 0 := by
      have : (27 : F) = 3 * 9 := by norm_num
      rw [this]; exact mul_ne_zero h3 h9
    have h64 : (64 : F) ≠ 0 := by
      have : (64 : F) = 4 * 4 * 4 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero h4 h4) h4
    field_simp [h3, h4, h9, h27, h64, h81, hZ, hp, hm]
    ring
  calc
    j0RHS b x1 * j0RHS b x2 * j0RHS b x3
      = (-c1 / D ^ 3) * (j0RHS b x1 * j0RHS b x2) ^ 2 := by rw [hgx3]; ring
    _ = (8 * c3 * (1 + t) ^ 3 / (9 * Z ^ 4 * (1 - t) ^ 3)) ^ 2 * (j0RHS b x1 * j0RHS b x2) ^ 2 := by
          rw [hcoeff]
    _ = ((8 * c3 * (1 + t) ^ 3 / (9 * Z ^ 4 * (1 - t) ^ 3)) * j0RHS b x1 * j0RHS b x2) ^ 2 := by
          ring

/-- **SVDW `j = 0` Total Curve Existence over any finite field `F` (`2 ≠ 0, 3 ≠ 0`)**:
    for every non-exceptional `u : F`, at least one of `x1, x2, x3` yields an affine
    point `(x_i, y)` directly on `E : y^2 = x^3 + b`. -/
theorem svdw_finiteField_j0_always_hits_curve {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (b Z c3 u : F) (hZ : Z ≠ 0)
    (hc3 : c3 ^ 2 = -3 * Z ^ 2 * (Z ^ 3 + b))
    (hp : 1 + u ^ 2 * (Z ^ 3 + b) ≠ 0)
    (hm : 1 - u ^ 2 * (Z ^ 3 + b) ≠ 0) :
    ∃ x y : F, y ^ 2 = j0RHS b x ∧
      (x = svdwX1 b Z c3 u ∨ x = svdwX2 b Z c3 u ∨ x = svdwX3 b Z u) := by
  have hsq := svdw_rfc9380_j0_exact_square h2 h3 b Z c3 u hZ hc3 hp hm
  dsimp only at hsq
  rcases svdw_three_product_square_guarantee _ _ _ _ hsq with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨svdwX1 b Z c3 u, y, by rw [hy]; ring, Or.inl rfl⟩
  · exact ⟨svdwX2 b Z c3 u, y, by rw [hy]; ring, Or.inr (Or.inl rfl)⟩
  · exact ⟨svdwX3 b Z u, y, by rw [hy]; ring, Or.inr (Or.inr rfl)⟩

/-! ## Section 4: Universal Wahby-Boneh / Vélu `3`-Isogeny onto `j = 0` (`E'_c → E_{b = c^3/4}`) -/

/-- **General Rational Isogeny Curve-Transport Theorem**: any rational map
    `(N_x / D_x, y * N_y / D_y)` satisfying the homogeneous polynomial curve identity
    `D_y^2 (N_x^3 + b D_x^3) = D_x^3 N_y^2 (x^3 + A x + B)` maps every affine point
    `(x, y)` on `E' : y^2 = x^3 + A x + B` (with `D_x, D_y ≠ 0`) onto `E : Y^2 = X^3 + b`. -/
theorem general_rational_isogeny_transport {F : Type*} [Field F]
    (A B b x y Nx Dx Ny Dy : F)
    (hon : y ^ 2 = swRHS A B x)
    (hDx : Dx ≠ 0) (hDy : Dy ≠ 0)
    (hid : Dy ^ 2 * (Nx ^ 3 + b * Dx ^ 3) = Dx ^ 3 * Ny ^ 2 * swRHS A B x) :
    (y * Ny / Dy) ^ 2 = j0RHS b (Nx / Dx) := by
  unfold j0RHS
  rw [mul_div_assoc, mul_pow, hon]
  field_simp [hDx, hDy]
  linear_combination -hid

/-- Universal Wahby-Boneh / Vélu `3`-isogeny `X`-coordinate from `E'_c : y^2 = x^3 - 30 c^2 x + 253 b`
    onto `E : Y^2 = X^3 + b` (`c^3 = 4 b`). -/
def velu3J0X {F : Type*} [Field F] (c x : F) : F :=
  (x ^ 3 - 6 * c * x ^ 2 + 3 * c ^ 2 * x + 19 * c ^ 3) / (9 * (x - 3 * c) ^ 2)

/-- Universal Wahby-Boneh / Vélu `3`-isogeny `Y`-coordinate. -/
def velu3J0Y {F : Type*} [Field F] (c x y : F) : F :=
  y * (x ^ 3 - 9 * c * x ^ 2 + 33 * c ^ 2 * x - 47 * c ^ 3) / (27 * (x - 3 * c) ^ 3)

/-- Exact `3`-division polynomial root: for `c^3 = 4 b`, `x0 = 3 c` is a root of
    `ψ_3(x) = 3 x^4 + 6 A x^2 + 12 B x - A^2` on `E'_c : y^2 = x^3 - 30 c^2 x + 253 b`,
    with `g(x0) = b`. -/
theorem velu3_j0_division_poly_root {R : Type*} [CommRing R] (c b : R) (hc : c ^ 3 = 4 * b) :
    let x0 := 3 * c
    let A := -30 * c ^ 2
    let B := 253 * b
    3 * x0 ^ 4 + 6 * A * x0 ^ 2 + 12 * B * x0 - A ^ 2 = 0 ∧
    x0 ^ 3 + A * x0 + B = b := by
  dsimp only
  constructor
  · linear_combination -2277 * c * hc
  · linear_combination -63 * hc

/-- **Universal `729`-Cancelled Vélu `3`-Isogeny Ring Identity** (`c^3 = 4 b`):
    `4 * ((x^3 - 6 c x^2 + 3 c^2 x + 19 c^3)^3 + 729 b (x - 3 c)^6) =
     4 * ((x^3 - 9 c x^2 + 33 c^2 x - 47 c^3)^2 * (x^3 - 30 c^2 x + 253 b))`. -/
theorem velu3_j0_polynomial_identity_4 {R : Type*} [CommRing R] (c b x : R) (hc : c ^ 3 = 4 * b) :
    4 * ((x ^ 3 - 6 * c * x ^ 2 + 3 * c ^ 2 * x + 19 * c ^ 3) ^ 3 + 729 * b * (x - 3 * c) ^ 6) =
    4 * ((x ^ 3 - 9 * c * x ^ 2 + 33 * c ^ 2 * x - 47 * c ^ 3) ^ 2 * (x ^ 3 - 30 * c ^ 2 * x + 253 * b)) := by
  have h4b : 4 * b = c ^ 3 := hc.symm
  linear_combination
    (729 * (x - 3 * c) ^ 6 - 253 * (x ^ 3 - 9 * c * x ^ 2 + 33 * c ^ 2 * x - 47 * c ^ 3) ^ 2) * h4b

/-- **Universal Wahby-Boneh / Vélu `3`-Isogeny Curve Transport onto `j = 0`**
    (specializing verbatim to RFC 9380 Appendix E.2 `secp256k1` when `b = 7`, `B = 253 * 7 = 1771`):
    every affine point `(x, y)` on `E'_c : y^2 = x^3 - 30 c^2 x + 253 b` with `x ≠ 3 c` maps
    strictly onto `E : Y^2 = X^3 + b`. -/
theorem velu3_j0_rational_map_on_curve {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c b x y : F) (hc : c ^ 3 = 4 * b)
    (hon : y ^ 2 = swRHS (-30 * c ^ 2) (253 * b) x)
    (hx : x - 3 * c ≠ 0) :
    (velu3J0Y c x y) ^ 2 = j0RHS b (velu3J0X c x) := by
  have h4 : (4 : F) ≠ 0 := by
    intro h; apply h2
    have : (2 : F) * 2 = 0 := by linear_combination h
    exact mul_self_eq_zero.mp this
  have h9 : (9 : F) ≠ 0 := by
    intro h; apply h3
    have : (3 : F) * 3 = 0 := by linear_combination h
    exact mul_self_eq_zero.mp this
  have h27 : (27 : F) ≠ 0 := by
    intro h; apply h3
    have : (3 : F) * (3 * 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h0
    · exact mul_self_eq_zero.mp h0
  have hpoly : (x ^ 3 - 6 * c * x ^ 2 + 3 * c ^ 2 * x + 19 * c ^ 3) ^ 3 + 729 * b * (x - 3 * c) ^ 6 =
      (x ^ 3 - 9 * c * x ^ 2 + 33 * c ^ 2 * x - 47 * c ^ 3) ^ 2 * (x ^ 3 - 30 * c ^ 2 * x + 253 * b) := by
    exact mul_left_cancel₀ h4 (velu3_j0_polynomial_identity_4 c b x hc)
  apply general_rational_isogeny_transport (-30 * c ^ 2) (253 * b) b x y
    (x ^ 3 - 6 * c * x ^ 2 + 3 * c ^ 2 * x + 19 * c ^ 3)
    (9 * (x - 3 * c) ^ 2)
    (x ^ 3 - 9 * c * x ^ 2 + 33 * c ^ 2 * x - 47 * c ^ 3)
    (27 * (x - 3 * c) ^ 3)
    hon
    (mul_ne_zero h9 (pow_ne_zero 2 hx))
    (mul_ne_zero h27 (pow_ne_zero 3 hx))
  unfold swRHS
  linear_combination 729 * (x - 3 * c) ^ 6 * hpoly

/-- Wahby-Boneh `3`-isogeny is equivariant with respect to elliptic-curve negation `(x, -y)`. -/
theorem velu3_j0_negation_equivariant {F : Type*} [Field F] (c x y : F) :
    velu3J0Y c x (-y) = -velu3J0Y c x y := by
  unfold velu3J0Y; ring

/-- **End-to-End SSWU + Wahby-Boneh `3`-Isogeny onto `j = 0` (`E : Y^2 = X^3 + b`)**:
    over any finite field `F` of characteristic `≠ 2, 3, 5`, any non-kernel point produced by
    Simplified SWU on `E'_c` maps directly onto `E : Y^2 = X^3 + b`. -/
theorem sswu_composed_velu3_hits_j0 {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0)
    (c b Z u : F) (hc : c ^ 3 = 4 * b) (hcne : c ≠ 0)
    (hZ : ¬ IsSquare Z)
    (hfb : IsSquare (swRHS (-30 * c ^ 2) (253 * b) (253 * b / (Z * (-30 * c ^ 2)))))
    (hker1 : sswuX1 (-30 * c ^ 2) (253 * b) Z u - 3 * c ≠ 0)
    (hker2 : sswuX2 (-30 * c ^ 2) (253 * b) Z u - 3 * c ≠ 0)
    (hker3 : 253 * b / (Z * (-30 * c ^ 2)) - 3 * c ≠ 0) :
    ∃ X Y : F, Y ^ 2 = j0RHS b X := by
  have hA : (-30 * c ^ 2 : F) ≠ 0 := by
    have h30 : (-30 : F) ≠ 0 := by
      have : (-30 : F) = -((2 : F) * 3 * 5) := by ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 h3) h5)
    exact mul_ne_zero h30 (pow_ne_zero 2 hcne)
  rcases sswu_finiteField_always_hits_curve (-30 * c ^ 2) (253 * b) Z hA hZ hfb u with
    ⟨x, y, hon, hxcase⟩
  have hxne : x - 3 * c ≠ 0 := by
    rcases hxcase with rfl | rfl | rfl
    · exact hker1
    · exact hker2
    · exact hker3
  exact ⟨velu3J0X c x, velu3J0Y c x y,
    velu3_j0_rational_map_on_curve h2 h3 c b x y hc hon hxne⟩

/-! ## Section 5: Brier et al. (CRYPTO 2010 / RFC 9380 §5) Uniformity, Fiber, & Convolution Bounds -/

/-- **Exact `L2` Uniformity / Collision-Variance Identity in `ℚ`**:
    for any probability distribution `μ : G → ℚ` (`∑ g, μ g = 1`) on a nonempty finite type `G`,
    `∑ g, (μ g - 1 / |G|)^2 = (∑ g, μ g ^ 2) - 1 / |G|`. -/
theorem distribution_l2_variance_identity {G : Type*} [Fintype G] [Nonempty G]
    (μ : G → ℚ) (hsum : ∑ g : G, μ g = 1) :
    ∑ g : G, (μ g - 1 / (Fintype.card G : ℚ)) ^ 2 =
      (∑ g : G, (μ g) ^ 2) - 1 / (Fintype.card G : ℚ) := by
  have hcard : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ g : G, (μ g - 1 / (Fintype.card G : ℚ)) ^ 2 =
      (μ g) ^ 2 - (2 / (Fintype.card G : ℚ)) * μ g + (1 / (Fintype.card G : ℚ)) ^ 2 := by
    intro g; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- **Cauchy-Schwarz `L1`-to-`L2` TVD Bound in `ℚ`**:
    `(∑ g, |μ g - 1 / |G||)^2 ≤ |G| * ∑ g, (μ g - 1 / |G|)^2`. -/
theorem tvd_l1_sq_le_card_mul_l2 {G : Type*} [Fintype G] (μ : G → ℚ) :
    (∑ g : G, |μ g - 1 / (Fintype.card G : ℚ)|) ^ 2 ≤
      (Fintype.card G : ℚ) * ∑ g : G, (μ g - 1 / (Fintype.card G : ℚ)) ^ 2 := by
  set a : G → ℚ := fun g => |μ g - 1 / (Fintype.card G : ℚ)|
  have hnn : 0 ≤ ∑ x : G, ∑ y : G, (a x - a y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ x : G, ∑ y : G, (a x - a y) ^ 2 =
      2 * ((Fintype.card G : ℚ) * ∑ x : G, (a x) ^ 2 - (∑ x : G, a x) ^ 2) := by
    have h1 : ∀ x y : G, (a x - a y) ^ 2 = (a x) ^ 2 - 2 * (a x * a y) + (a y) ^ 2 := by
      intro x y; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  have hle : (∑ x : G, a x) ^ 2 ≤ (Fintype.card G : ℚ) * ∑ x : G, (a x) ^ 2 := by
    linarith
  have hsq : ∀ x : G, (a x) ^ 2 = (μ x - 1 / (Fintype.card G : ℚ)) ^ 2 := by
    intro x; dsimp only [a]; exact sq_abs _
  simp_rw [hsq] at hle
  exact hle

/-- **Bounded-Fiber Collision Bound (Brier et al., CRYPTO 2010)**:
    for any map `f : U → G` whose fibers all satisfy `|f⁻¹(g)| ≤ B`, the pushforward
    distribution `μ(g) = |f⁻¹(g)| / |U|` has collision probability `∑ μ(g)^2 ≤ B / |U|`. -/
theorem bounded_fiber_collision_bound {U G : Type*} [Fintype U] [DecidableEq U]
    [Fintype G] [DecidableEq G]
    (hU : 0 < Fintype.card U) (f : U → G) (B : ℕ)
    (hB : ∀ g : G, (Finset.univ.filter (fun u : U => f u = g)).card ≤ B) :
    ∑ g : G, (((Finset.univ.filter (fun u : U => f u = g)).card : ℚ) / (Fintype.card U : ℚ)) ^ 2 ≤
      (B : ℚ) / (Fintype.card U : ℚ) := by
  have hUpos : (0 : ℚ) < Fintype.card U := Nat.cast_pos.mpr hU
  have hUne : (Fintype.card U : ℚ) ≠ 0 := ne_of_gt hUpos
  have hstep : ∀ g : G,
      (((Finset.univ.filter (fun u : U => f u = g)).card : ℚ) / (Fintype.card U : ℚ)) ^ 2 ≤
      ((B : ℚ) / (Fintype.card U : ℚ)) *
        (((Finset.univ.filter (fun u : U => f u = g)).card : ℚ) / (Fintype.card U : ℚ)) := by
    intro g
    set c : ℚ := ((Finset.univ.filter (fun u : U => f u = g)).card : ℚ)
    have hc0 : 0 ≤ c / (Fintype.card U : ℚ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hUpos)
    have hcB : c / (Fintype.card U : ℚ) ≤ (B : ℚ) / (Fintype.card U : ℚ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB g)) (le_of_lt hUpos)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hcB hc0
  have hsum_le := Finset.sum_le_sum (fun g (_ : g ∈ Finset.univ) => hstep g)
  rw [← Finset.mul_sum] at hsum_le
  have hpart : ∑ g : G, (Finset.univ.filter (fun u : U => f u = g)).card = Fintype.card U := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp
    · intro g1 _ g2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      exact hne (hu1.symm.trans hu2)
  have hprob1 :
      ∑ g : G, ((Finset.univ.filter (fun u : U => f u = g)).card : ℚ) / (Fintype.card U : ℚ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hpart, div_self hUne]
  rw [hprob1, mul_one] at hsum_le
  exact hsum_le

/-- Additive group convolution `(ν * μ)(g) = ∑ h, ν(h) * μ(g - h)` modeling two-map hashing
    `H(u1, u2) = f(u1) + f(u2)` (RFC 9380 §5 / Brier et al.). -/
def groupConv {G : Type*} [Fintype G] [AddCommGroup G] (ν μ : G → ℚ) (g : G) : ℚ :=
  ∑ h : G, ν h * μ (g - h)

/-- **Two-Map Additive Convolution Uniformity Preservation**:
    convolving ANY probability distribution `ν` (`∑ ν = 1`) with the uniform distribution on `G`
    yields exact uniformity `1 / |G|` at every group element `g`. -/
theorem groupConv_uniform_preserving {G : Type*} [Fintype G] [AddCommGroup G]
    (ν : G → ℚ) (hsum : ∑ h : G, ν h = 1) (g : G) :
    groupConv ν (fun _ => 1 / (Fintype.card G : ℚ)) g = 1 / (Fintype.card G : ℚ) := by
  unfold groupConv
  rw [← Finset.sum_mul, hsum, one_mul]

/-- **Two-Map Convolution Probability Normalization**:
    if `ν` and `μ` are probability distributions on a finite abelian group `G`, then their
    additive convolution `groupConv ν μ` sums to `1`. -/
theorem groupConv_sum_eq_one {G : Type*} [Fintype G] [AddCommGroup G]
    (ν μ : G → ℚ) (hν : ∑ g : G, ν g = 1) (hμ : ∑ g : G, μ g = 1) :
    ∑ g : G, groupConv ν μ g = 1 := by
  unfold groupConv
  rw [Finset.sum_comm]
  have hshift : ∀ h : G, ∑ g : G, ν h * μ (g - h) = ν h := by
    intro h
    rw [← Finset.mul_sum]
    have hbij : ∑ g : G, μ (g - h) = ∑ g : G, μ g :=
      Fintype.sum_equiv (Equiv.subRight h) _ _ (fun _ => rfl)
    rw [hbij, hμ, mul_one]
  simp_rw [hshift]
  exact hν

end HashToCurveJ0
