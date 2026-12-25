import Mathlib.Tactic

namespace ECDLP.R1070

/-- Montgomery parameter A = 2(a + d)/(a - d) associated to twisted Edwards (a, d). -/
def edToMontA {F : Type*} [Field F] (a d : F) : F :=
  2 * (a + d) / (a - d)

/-- Montgomery parameter B = 4/(a - d) associated to twisted Edwards (a, d). -/
def edToMontB {F : Type*} [Field F] (a d : F) : F :=
  4 / (a - d)

/-- Forward birational u-coordinate u = (1 + y)/(1 - y). -/
def edToMontU {F : Type*} [Field F] (y : F) : F :=
  (1 + y) / (1 - y)

/-- Forward birational v-coordinate v = (1 + y)/((1 - y) * x). -/
def edToMontV {F : Type*} [Field F] (x y : F) : F :=
  (1 + y) / ((1 - y) * x)

/-- Inverse twisted Edwards parameter a = (A + 2)/B. -/
def montToEdA {F : Type*} [Field F] (A B : F) : F :=
  (A + 2) / B

/-- Inverse twisted Edwards parameter d = (A - 2)/B. -/
def montToEdD {F : Type*} [Field F] (A B : F) : F :=
  (A - 2) / B

/-- Inverse birational x-coordinate x = u/v. -/
def montToEdX {F : Type*} [Field F] (u v : F) : F :=
  u / v

/-- Inverse birational y-coordinate y = (u - 1)/(u + 1). -/
def montToEdY {F : Type*} [Field F] (u : F) : F :=
  (u - 1) / (u + 1)

/-- Unconditional cleared-denominator CommRing identity underlying the twisted Edwards
to Montgomery birational map (requires neither Field nor nonzero denominators). -/
theorem ed_to_mont_poly_identity {R : Type*} [CommRing R] {a d x y : R}
    (hed : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    4 * (1 + y) ^ 2 * (1 - y) =
      x ^ 2 * ((a - d) * (1 + y) ^ 3 +
        2 * (a + d) * (1 + y) ^ 2 * (1 - y) +
        (a - d) * (1 + y) * (1 - y) ^ 2) := by
  linear_combination -4 * (1 + y) * hed

/-- Reduction contract ECDLP.R1070.H3: for any field F and a, d, x, y ∈ F with
a ≠ d, x ≠ 0, 1 - y ≠ 0, and a x^2 + y^2 = 1 + d x^2 y^2, setting
A = 2(a + d)/(a - d), B = 4/(a - d), u = (1 + y)/(1 - y), v = (1 + y)/((1 - y) x),
we have B v^2 = u^3 + A u^2 + u. -/
theorem H3 {F : Type*} [Field F] (a d x y : F)
    (had : a ≠ d) (hx : x ≠ 0) (hy : 1 - y ≠ 0)
    (hed : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    (4 / (a - d)) * ((1 + y) / ((1 - y) * x)) ^ 2 =
      ((1 + y) / (1 - y)) ^ 3 +
        (2 * (a + d) / (a - d)) * ((1 + y) / (1 - y)) ^ 2 +
        (1 + y) / (1 - y) := by
  have hsub : a - d ≠ 0 := sub_ne_zero.mpr had
  have hpoly := ed_to_mont_poly_identity hed
  field_simp [hsub, hx, hy]
  linear_combination -4 * (1 + y) * hed

/-- Named-definition form of ECDLP.R1070.H3. -/
theorem edToMont_soundness {F : Type*} [Field F] (a d x y : F)
    (had : a ≠ d) (hx : x ≠ 0) (hy : 1 - y ≠ 0)
    (hed : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    edToMontB a d * edToMontV x y ^ 2 =
      edToMontU y ^ 3 + edToMontA a d * edToMontU y ^ 2 + edToMontU y :=
  H3 a d x y had hx hy hed

/-- Inverse birational map soundness: for any field F and B ≠ 0, v ≠ 0, u + 1 ≠ 0,
B v^2 = u^3 + A u^2 + u implies (u/v, (u - 1)/(u + 1)) lies on the twisted Edwards curve
with parameters a = (A + 2)/B and d = (A - 2)/B. -/
theorem montToEd_soundness {F : Type*} [Field F] (A B u v : F)
    (hB : B ≠ 0) (hv : v ≠ 0) (hu1 : u + 1 ≠ 0)
    (hM : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u) :
    montToEdA A B * montToEdX u v ^ 2 + montToEdY u ^ 2 =
      1 + montToEdD A B * montToEdX u v ^ 2 * montToEdY u ^ 2 := by
  unfold montToEdA montToEdD montToEdX montToEdY
  field_simp [hB, hv, hu1]
  linear_combination -4 * u * hM

/-- Two-sided parameter roundtrip: twisted Edwards -> Montgomery -> twisted Edwards. -/
theorem ed_mont_param_roundtrip {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a d : F) (had : a ≠ d) :
    montToEdA (edToMontA a d) (edToMontB a d) = a ∧
    montToEdD (edToMontA a d) (edToMontB a d) = d := by
  have hsub : a - d ≠ 0 := sub_ne_zero.mpr had
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  unfold montToEdA montToEdD edToMontA edToMontB
  constructor
  · field_simp [hsub, h4]
    ring
  · field_simp [hsub, h4]
    ring

/-- Two-sided parameter roundtrip: Montgomery -> twisted Edwards -> Montgomery. -/
theorem mont_ed_param_roundtrip {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (A B : F) (hB : B ≠ 0) :
    edToMontA (montToEdA A B) (montToEdD A B) = A ∧
    edToMontB (montToEdA A B) (montToEdD A B) = B := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have hdiff : (A + 2) / B - (A - 2) / B = 4 / B := by
    field_simp [hB]
    ring
  have hdiff_ne : (A + 2) / B - (A - 2) / B ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero h4 hB
  unfold edToMontA edToMontB montToEdA montToEdD
  constructor
  · rw [hdiff]
    field_simp [hB, h4]
    ring
  · rw [hdiff]
    field_simp [hB, h4]

/-- Two-sided point roundtrip: twisted Edwards -> Montgomery -> twisted Edwards. -/
theorem ed_mont_point_roundtrip {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy1 : 1 - y ≠ 0) (hy2 : 1 + y ≠ 0) :
    montToEdX (edToMontU y) (edToMontV x y) = x ∧
    montToEdY (edToMontU y) = y := by
  unfold montToEdX montToEdY edToMontU edToMontV
  have hsum : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by
    field_simp [hy1]
    ring
  constructor
  · field_simp [hx, hy1, hy2]
  · rw [hsum]
    field_simp [h2, hy1]
    ring

/-- Two-sided point roundtrip: Montgomery -> twisted Edwards -> Montgomery. -/
theorem mont_ed_point_roundtrip {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (hu1 : u + 1 ≠ 0) :
    edToMontU (montToEdY u) = u ∧
    edToMontV (montToEdX u v) (montToEdY u) = v := by
  unfold edToMontU edToMontV montToEdX montToEdY
  have hdiff : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by
    field_simp [hu1]
    ring
  constructor
  · rw [hdiff]
    field_simp [h2, hu1]
    ring
  · rw [hdiff]
    field_simp [h2, hu, hv, hu1]
    ring

/-- Negation equivariance: twisted Edwards negation (-x, y) maps to Montgomery negation (u, -v). -/
theorem edToMont_neg_equivariant {F : Type*} [Field F] (x y : F) :
    edToMontU y = edToMontU y ∧ edToMontV (-x) y = -edToMontV x y := by
  unfold edToMontV
  constructor
  · rfl
  · rw [show (1 - y) * -x = -((1 - y) * x) by ring, div_neg]

/-- Smoothness equivalence identity: A^2 - 4 = 16 a d / (a - d)^2, proving that Montgomery
nonsingularity B (A^2 - 4) ≠ 0 is equivalent to twisted Edwards nonsingularity a d (a - d) ≠ 0. -/
theorem edToMont_smoothness_identity {F : Type*} [Field F] (a d : F) (had : a ≠ d) :
    edToMontA a d ^ 2 - 4 = 16 * a * d / (a - d) ^ 2 := by
  have hsub : a - d ≠ 0 := sub_ne_zero.mpr had
  unfold edToMontA
  field_simp [hsub]
  ring

/-- Ed25519 specialization (a = -1): A = 2(1 - d)/(1 + d) and B = -4/(1 + d) when 1 + d ≠ 0. -/
theorem ed25519_param_specialization {F : Type*} [Field F] (d : F) (hd : 1 + d ≠ 0) :
    edToMontA (-1) d = 2 * (1 - d) / (1 + d) ∧ edToMontB (-1) d = -4 / (1 + d) := by
  have hsub : (-1 : F) - d = -(1 + d) := by ring
  have hne : (-1 : F) - d ≠ 0 := by
    rw [hsub]
    exact neg_ne_zero.mpr hd
  unfold edToMontA edToMontB
  constructor
  · field_simp [hne, hd]
    ring
  · field_simp [hne, hd]
    ring

end ECDLP.R1070
