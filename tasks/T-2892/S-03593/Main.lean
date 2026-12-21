import Mathlib.Tactic

/-!
# Montgomery (1987) Birational Equivalence to Twisted Edwards & x-Only Ladder Formulas

Standalone Lean 4 + Mathlib formalization of Montgomery elliptic curves
`M_{A,B}(F) : B * y^2 = x^3 + A * x^2 + x` (`char(F) ≠ 2`, `B ≠ 0`, `A^2 ≠ 4`):

1. **Exact birational equivalence** with twisted Edwards curve
   `a * u^2 + v^2 = 1 + d * u^2 * v^2` (`a = (A + 2) / B`, `d = (A - 2) / B`):
   - forward map `montToEd (x, y) = (x / y, (x - 1) / (x + 1))` preserves curve equation;
   - inverse map `edToMont (u, v) = ((1 + v) / (1 - v), (1 + v) / ((1 - v) * u))` preserves curve equation;
   - exact two-sided inverse (`edToMont (montToEd P) = P` and `montToEd (edToMont Q) = Q`).
2. **Exact Montgomery `x`-only doubling formula (`xDBL`):**
   `X₂ = (X + Z)^2 * (X - Z)^2`, `Z₂ = 4 * X * Z * ((X - Z)^2 + ((A + 2) / 4) * 4 * X * Z)`
   agrees identically with the affine Montgomery tangent-doubling `x`-coordinate
   `((x^2 - 1)^2) / (4 * x * (x^2 + A * x + 1))`.
3. **Exact Montgomery `x`-only differential addition identity (`xADD`):**
   for distinct affine points `P = (x₁, y₁)`, `Q = (x₂, y₂)` on `M_{A,B}` with `x₁ ≠ x₂`,
   the chord-addition `x`-coordinates satisfy Montgomery's exact product identity
   `x(P + Q) * x(P - Q) = ((x₁ * x₂ - 1) / (x₁ - x₂))^2`,
   and the projective differential-addition formula
   `X₃ = Z_d * ((X₁ - Z₁)(X₂ + Z₂) + (X₁ + Z₁)(X₂ - Z₂))^2`,
   `Z₃ = X_d * ((X₁ - Z₁)(X₂ + Z₂) - (X₁ + Z₁)(X₂ - Z₂))^2`
   recovers `x(P + Q)` identically.
-/

namespace MontgomeryEquiv

variable {F : Type*} [Field F]

/-- Montgomery curve predicate `B * y^2 = x^3 + A * x^2 + x`. -/
def OnMont (A B : F) (P : F × F) : Prop :=
  B * P.2 ^ 2 = P.1 ^ 3 + A * P.1 ^ 2 + P.1

/-- Twisted Edwards curve predicate `a * u^2 + v^2 = 1 + d * u^2 * v^2`. -/
def OnEd (a d : F) (Q : F × F) : Prop :=
  a * Q.1 ^ 2 + Q.2 ^ 2 = 1 + d * Q.1 ^ 2 * Q.2 ^ 2

/-- Forward birational map `M_{A,B} → E_{(A+2)/B, (A-2)/B}`. -/
def montToEd (P : F × F) : F × F :=
  (P.1 / P.2, (P.1 - 1) / (P.1 + 1))

/-- Inverse birational map `E_{(A+2)/B, (A-2)/B} → M_{A,B}`. -/
def edToMont (Q : F × F) : F × F :=
  ((1 + Q.2) / (1 - Q.2), (1 + Q.2) / ((1 - Q.2) * Q.1))

/-- Forward map preserves curve equations away from `y = 0` and `x = -1`. -/
theorem montToEd_onEd (A B : F) (hB : B ≠ 0) {P : F × F}
    (hP : OnMont A B P) (hy : P.2 ≠ 0) (hx1 : P.1 + 1 ≠ 0) :
    OnEd ((A + 2) / B) ((A - 2) / B) (montToEd P) := by
  unfold OnEd montToEd
  dsimp only
  field_simp [hB, hy, hx1]
  have hc : B * P.2 ^ 2 = P.1 ^ 3 + A * P.1 ^ 2 + P.1 := hP
  linear_combination -4 * P.1 * hc

/-- Inverse map preserves curve equations away from `v = 1` and `u = 0`. -/
theorem edToMont_onMont (A B : F) (hB : B ≠ 0) {Q : F × F}
    (hQ : OnEd ((A + 2) / B) ((A - 2) / B) Q) (hv1 : 1 - Q.2 ≠ 0) (hu : Q.1 ≠ 0) :
    OnMont A B (edToMont Q) := by
  unfold OnMont edToMont
  dsimp only
  have hQ' : (A + 2) * Q.1 ^ 2 + B * Q.2 ^ 2 = B + (A - 2) * Q.1 ^ 2 * Q.2 ^ 2 := by
    have h := hQ
    unfold OnEd at h
    field_simp [hB] at h
    linear_combination h
  field_simp [hv1, hu]
  linear_combination -(1 + Q.2) * hQ'

/-- Exact left inverse: `edToMont (montToEd P) = P` away from `x = 0, y = 0, x = -1`. -/
theorem edToMont_montToEd (h2 : (2 : F) ≠ 0) {P : F × F}
    (hx : P.1 ≠ 0) (hy : P.2 ≠ 0) (hx1 : P.1 + 1 ≠ 0) :
    edToMont (montToEd P) = P := by
  unfold edToMont montToEd
  dsimp only
  have hsub : 1 - (P.1 - 1) / (P.1 + 1) = 2 / (P.1 + 1) := by
    field_simp [hx1]; ring
  have hadd : 1 + (P.1 - 1) / (P.1 + 1) = 2 * P.1 / (P.1 + 1) := by
    field_simp [hx1]; ring
  rw [hsub, hadd]
  ext
  · field_simp [h2, hx1]
  · field_simp [h2, hx, hy, hx1]

/-- Exact right inverse: `montToEd (edToMont Q) = Q` away from `v = -1, v = 1, u = 0`. -/
theorem montToEd_edToMont (h2 : (2 : F) ≠ 0) {Q : F × F}
    (hv_p : 1 + Q.2 ≠ 0) (hv_m : 1 - Q.2 ≠ 0) (hu : Q.1 ≠ 0) :
    montToEd (edToMont Q) = Q := by
  unfold montToEd edToMont
  dsimp only
  ext
  · field_simp [hv_p, hv_m, hu]
  · have hnum : (1 + Q.2) / (1 - Q.2) - 1 = 2 * Q.2 / (1 - Q.2) := by
      field_simp [hv_m]; ring
    have hden : (1 + Q.2) / (1 - Q.2) + 1 = 2 / (1 - Q.2) := by
      field_simp [hv_m]; ring
    rw [hnum, hden]
    field_simp [h2, hv_m]

/-- Affine Montgomery doubling `x`-coordinate formula (tangent slope `m = (3x^2+2Ax+1)/(2By)`). -/
def montDblX (A B x y : F) : F :=
  let m := (3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)
  B * m ^ 2 - A - 2 * x

/-- Projective Montgomery `x`-only doubling (`xDBL`). -/
def montXDBL (A X Z : F) : F × F :=
  let u := (X + Z) ^ 2
  let v := (X - Z) ^ 2
  let diff := u - v
  (u * v, diff * (v + ((A + 2) / 4) * diff))

/-- Exact equivalence between projective `montXDBL` and affine tangent doubling `montDblX`. -/
theorem montXDBL_eq_montDblX (A B x y : F) (h2 : (2 : F) ≠ 0) (hB : B ≠ 0)
    (hP : OnMont A B (x, y)) (hy : y ≠ 0) :
    let (X2, Z2) := montXDBL A x 1
    Z2 ≠ 0 ∧ X2 / Z2 = montDblX A B x y := by
  dsimp [montXDBL, montDblX]
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hc : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x := hP
  have hZ2_eq : ((x + 1) ^ 2 - (x - 1) ^ 2) *
      ((x - 1) ^ 2 + (A + 2) / 4 * ((x + 1) ^ 2 - (x - 1) ^ 2)) =
      4 * B * y ^ 2 := by
    field_simp [h4]
    linear_combination -16 * hc
  have hZ2_ne : ((x + 1) ^ 2 - (x - 1) ^ 2) *
      ((x - 1) ^ 2 + (A + 2) / 4 * ((x + 1) ^ 2 - (x - 1) ^ 2)) ≠ 0 := by
    rw [hZ2_eq]
    exact mul_ne_zero (mul_ne_zero h4 hB) (pow_ne_zero 2 hy)
  refine ⟨hZ2_ne, ?_⟩
  rw [hZ2_eq]
  have hden : 2 * B * y ≠ 0 := mul_ne_zero (mul_ne_zero h2 hB) hy
  have hden4 : 4 * B * y ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero h4 hB) (pow_ne_zero 2 hy)
  field_simp [hden, hden4, h4, h2, hB, hy]
  linear_combination 16 * (A + 2 * x) * hc

/-- Homogeneity of `montXDBL`: scaling `(X, Z)` by any nonzero `λ` preserves `X₂ / Z₂`. -/
theorem montXDBL_scale (A X Z lam : F) (_hlam : lam ≠ 0) :
    let (X1, Z1) := montXDBL A X Z
    let (X2, Z2) := montXDBL A (lam * X) (lam * Z)
    X2 = lam ^ 4 * X1 ∧ Z2 = lam ^ 4 * Z1 := by
  dsimp [montXDBL]
  constructor <;> ring

/-- Affine Montgomery chord-addition `x`-coordinate. -/
def montChordX (A B x1 y1 x2 y2 : F) : F :=
  let m := (y2 - y1) / (x2 - x1)
  B * m ^ 2 - A - x1 - x2

/-- Exact Montgomery product identity:
`x(P + Q) * x(P - Q) = ((x₁ * x₂ - 1) / (x₁ - x₂))^2` for distinct `x₁ ≠ x₂` on `M_{A,B}`. -/
theorem mont_add_sub_prod (A B : F) {P Q : F × F}
    (hP : OnMont A B P) (hQ : OnMont A B Q) (hdx : P.1 - Q.1 ≠ 0) :
    montChordX A B P.1 P.2 Q.1 Q.2 * montChordX A B P.1 P.2 Q.1 (-Q.2) =
    ((P.1 * Q.1 - 1) / (P.1 - Q.1)) ^ 2 := by
  unfold montChordX
  dsimp only
  have hdx' : Q.1 - P.1 ≠ 0 := by intro h; apply hdx; linear_combination -h
  have hswap : (P.1 * Q.1 - 1) / (P.1 - Q.1) = -((P.1 * Q.1 - 1) / (Q.1 - P.1)) := by
    rw [show P.1 - Q.1 = -(Q.1 - P.1) by ring, div_neg]
  rw [hswap, neg_sq]
  field_simp [hdx']
  have h1 : B * P.2 ^ 2 = P.1 ^ 3 + A * P.1 ^ 2 + P.1 := hP
  have h2e : B * Q.2 ^ 2 = Q.1 ^ 3 + A * Q.1 ^ 2 + Q.1 := hQ
  set x1 := P.1; set y1 := P.2; set x2 := Q.1; set y2 := Q.2
  have hsum : B * (y2 ^ 2 + y1 ^ 2) = x1 ^ 3 + x2 ^ 3 + A * (x1 ^ 2 + x2 ^ 2) + x1 + x2 := by
    linear_combination h1 + h2e
  have hdiff_sq : (B * (y2 ^ 2 - y1 ^ 2)) ^ 2 =
      ((x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + A * (x2 + x1) + 1)) ^ 2 := by
    have : B * (y2 ^ 2 - y1 ^ 2) = (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + A * (x2 + x1) + 1) := by
      linear_combination h2e - h1
    rw [this]
  have hL :
      (B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) *
      (B * (-y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) =
      (B * (y2 ^ 2 - y1 ^ 2)) ^ 2 -
      2 * (B * (y2 ^ 2 + y1 ^ 2)) * (A + x1 + x2) * (x2 - x1) ^ 2 +
      (A + x1 + x2) ^ 2 * (x2 - x1) ^ 4 := by
    ring
  have hwrap :
      (B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) *
      (B * (-y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) =
      ((x1 * x2 - 1) * (x2 - x1)) ^ 2 := by
    rw [hL, hdiff_sq, hsum]
    ring
  linear_combination hwrap

/-- Projective Montgomery `x`-only differential addition (`xADD`). -/
def montXADD (XP ZP XQ ZQ Xd Zd : F) : F × F :=
  let u := (XP - ZP) * (XQ + ZQ)
  let v := (XP + ZP) * (XQ - ZQ)
  (Zd * (u + v) ^ 2, Xd * (u - v) ^ 2)

/-- Exact algebraic agreement of projective `montXADD` with Montgomery's product identity. -/
theorem montXADD_eq_chord (A B : F) (h2 : (2 : F) ≠ 0) {P Q : F × F}
    (hP : OnMont A B P) (hQ : OnMont A B Q) (hdx : P.1 - Q.1 ≠ 0)
    (hsub_ne : montChordX A B P.1 P.2 Q.1 (-Q.2) ≠ 0) :
    let (X3, Z3) := montXADD P.1 1 Q.1 1 (montChordX A B P.1 P.2 Q.1 (-Q.2)) 1
    Z3 ≠ 0 ∧ X3 / Z3 = montChordX A B P.1 P.2 Q.1 Q.2 := by
  dsimp [montXADD]
  have hdiff_id : (P.1 - 1) * (Q.1 + 1) - (P.1 + 1) * (Q.1 - 1) = 2 * (P.1 - Q.1) := by ring
  have hsum_id : (P.1 - 1) * (Q.1 + 1) + (P.1 + 1) * (Q.1 - 1) = 2 * (P.1 * Q.1 - 1) := by ring
  rw [hdiff_id, hsum_id]
  have hprod := mont_add_sub_prod A B hP hQ hdx
  have h4_ne : ((2 : F) * (P.1 - Q.1)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero h2 hdx)
  refine ⟨mul_ne_zero hsub_ne h4_ne, ?_⟩
  have hLHS : (2 * (P.1 * Q.1 - 1)) ^ 2 / (montChordX A B P.1 P.2 Q.1 (-Q.2) * (2 * (P.1 - Q.1)) ^ 2) =
      ((P.1 * Q.1 - 1) / (P.1 - Q.1)) ^ 2 / montChordX A B P.1 P.2 Q.1 (-Q.2) := by
    field_simp [hsub_ne, h2, hdx]
  change (1 * (2 * (P.1 * Q.1 - 1)) ^ 2) /
      (montChordX A B P.1 P.2 Q.1 (-Q.2) * (2 * (P.1 - Q.1)) ^ 2) =
      montChordX A B P.1 P.2 Q.1 Q.2
  rw [one_mul, hLHS, ← hprod, mul_div_cancel_right₀ _ hsub_ne]

/-- Homogeneity of `montXADD` under independent projective rescalings of `P`, `Q`, and `P-Q`. -/
theorem montXADD_scale (XP ZP XQ ZQ Xd Zd lp lq ld : F) :
    let (X1, Z1) := montXADD XP ZP XQ ZQ Xd Zd
    let (X2, Z2) := montXADD (lp * XP) (lp * ZP) (lq * XQ) (lq * ZQ) (ld * Xd) (ld * Zd)
    X2 = ld * lp ^ 2 * lq ^ 2 * X1 ∧ Z2 = ld * lp ^ 2 * lq ^ 2 * Z1 := by
  dsimp [montXADD]
  constructor <;> ring

end MontgomeryEquiv
