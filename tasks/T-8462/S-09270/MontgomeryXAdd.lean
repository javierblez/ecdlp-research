import Mathlib.Tactic

/-!
# T-8462 (ECDLP.R373.H2): Vieta Biquadratic `xADD` Identities & Differential Addition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only)
in namespace `ECDLP.R373` proving:

1. `H2`: Over any `CommRing R`, for points `(xP, yP)` and `(xQ, yQ)` on
   `B * y^2 = x^3 + A * x^2 + x`, the cleared-denominator sum and difference abscissae
   `sPlus  = B * (yP - yQ)^2 - (A + xP + xQ) * (xP - xQ)^2` and
   `sMinus = B * (yP + yQ)^2 - (A + xP + xQ) * (xP - xQ)^2` satisfy:
   - `sPlus + sMinus = 2 * (xP + xQ) * (xP * xQ + 1) + 4 * A * xP * xQ`
   - `sPlus * sMinus = (xP * xQ - 1)^2 * (xP - xQ)^2`
2. `xadd_projective_identities`: RFC 7748 projective differential addition `xADD`
   algebra `X_+ = 4 * Zm * (XP*XQ - ZP*ZQ)^2`, `Z_+ = 4 * Xm * (XP*ZQ - XQ*ZP)^2`,
   and tri-projective scaling homogeneity.
3. `xadd_comm`: Exact coordinatewise symmetry `xADD(P, Q, D) = xADD(Q, P, D)`.
4. `H2_field`: Over any `Field K`, exact affine differential-addition agreement
   `xaddX / xaddZ = sPlus / (xP - xQ)^2 = B * ((yP - yQ)/(xP - xQ))^2 - A - xP - xQ`.
-/

namespace ECDLP.R373

/-- RFC 7748 projective `xADD` numerator `X_+ = Zm * (DA + CB)^2`. -/
def xaddX {R : Type*} [CommRing R] (XP ZP XQ ZQ Zm : R) : R :=
  let DA := (XQ - ZQ) * (XP + ZP)
  let CB := (XQ + ZQ) * (XP - ZP)
  Zm * (DA + CB) ^ 2

/-- RFC 7748 projective `xADD` denominator `Z_+ = Xm * (DA - CB)^2`. -/
def xaddZ {R : Type*} [CommRing R] (XP ZP XQ ZQ Xm : R) : R :=
  let DA := (XQ - ZQ) * (XP + ZP)
  let CB := (XQ + ZQ) * (XP - ZP)
  Xm * (DA - CB) ^ 2

section CommRing

variable {R : Type*} [CommRing R]

/-- **T-8462 target theorem `ECDLP.R373.H2` over any commutative ring**:
exact Vieta biquadratic sum `s_+ + s_-` and product `s_+ * s_-` identities on
Montgomery curve `B * y^2 = x^3 + A * x^2 + x`. -/
theorem H2 (A B xP yP xQ yQ : R)
    (hP : B * yP ^ 2 = xP ^ 3 + A * xP ^ 2 + xP)
    (hQ : B * yQ ^ 2 = xQ ^ 3 + A * xQ ^ 2 + xQ) :
    let sPlus : R := B * (yP - yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2
    let sMinus : R := B * (yP + yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2
    sPlus + sMinus = 2 * (xP + xQ) * (xP * xQ + 1) + 4 * A * xP * xQ ∧
    sPlus * sMinus = (xP * xQ - 1) ^ 2 * (xP - xQ) ^ 2 := by
  intro sPlus sMinus
  have hsum : sPlus + sMinus = 2 * (xP + xQ) * (xP * xQ + 1) + 4 * A * xP * xQ := by
    dsimp only [sPlus, sMinus]
    calc
      (B * (yP - yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2) +
          (B * (yP + yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2)
        = 2 * (B * yP ^ 2) + 2 * (B * yQ ^ 2) - 2 * (A + xP + xQ) * (xP - xQ) ^ 2 := by ring
      _ = 2 * (xP ^ 3 + A * xP ^ 2 + xP) + 2 * (xQ ^ 3 + A * xQ ^ 2 + xQ) -
            2 * (A + xP + xQ) * (xP - xQ) ^ 2 := by rw [hP, hQ]
      _ = 2 * (xP + xQ) * (xP * xQ + 1) + 4 * A * xP * xQ := by ring
  have hprod : sPlus * sMinus = (xP * xQ - 1) ^ 2 * (xP - xQ) ^ 2 := by
    dsimp only [sPlus, sMinus]
    have hM : B * yP ^ 2 + B * yQ ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2 =
        (xP + xQ) * (xP * xQ + 1) + 2 * A * xP * xQ := by
      rw [hP, hQ]
      ring
    calc
      (B * (yP - yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2) *
          (B * (yP + yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2)
        = (B * yP ^ 2 + B * yQ ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2) ^ 2 -
            4 * (B * yP ^ 2) * (B * yQ ^ 2) := by ring
      _ = ((xP + xQ) * (xP * xQ + 1) + 2 * A * xP * xQ) ^ 2 -
            4 * (xP ^ 3 + A * xP ^ 2 + xP) * (xQ ^ 3 + A * xQ ^ 2 + xQ) := by
          rw [hM, hP, hQ]
      _ = (xP * xQ - 1) ^ 2 * (xP - xQ) ^ 2 := by ring
  exact ⟨hsum, hprod⟩

/-- RFC 7748 projective `xADD` algebraic forms and tri-projective scaling homogeneity. -/
theorem xadd_projective_identities (XP ZP XQ ZQ Xm Zm t1 t2 t3 : R) :
    xaddX XP ZP XQ ZQ Zm = 4 * Zm * (XP * XQ - ZP * ZQ) ^ 2 ∧
    xaddZ XP ZP XQ ZQ Xm = 4 * Xm * (XP * ZQ - XQ * ZP) ^ 2 ∧
    xaddX (t1 * XP) (t1 * ZP) (t2 * XQ) (t2 * ZQ) (t3 * Zm) =
      t1 ^ 2 * t2 ^ 2 * t3 * xaddX XP ZP XQ ZQ Zm ∧
    xaddZ (t1 * XP) (t1 * ZP) (t2 * XQ) (t2 * ZQ) (t3 * Xm) =
      t1 ^ 2 * t2 ^ 2 * t3 * xaddZ XP ZP XQ ZQ Xm := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [xaddX, xaddZ] <;> ring

/-- Exact symmetry of RFC 7748 `xADD` under swapping `P` and `Q`. -/
theorem xadd_comm (XP ZP XQ ZQ Xm Zm : R) :
    xaddX XP ZP XQ ZQ Zm = xaddX XQ ZQ XP ZP Zm ∧
    xaddZ XP ZP XQ ZQ Xm = xaddZ XQ ZQ XP ZP Xm := by
  constructor <;> dsimp only [xaddX, xaddZ] <;> ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Field-level exact differential addition**: projective RFC 7748 `xADD` on
`(XP : ZP)`, `(XQ : ZQ)` with difference `(Xm : Zm)` representing `x_{P-Q}` equals
the exact affine Montgomery sum abscissa `x_{P+Q} = B * ((yP - yQ)/(xP - xQ))^2 - A - xP - xQ`. -/
theorem H2_field (A B xP yP xQ yQ XP ZP XQ ZQ Xm Zm : K)
    (hP : B * yP ^ 2 = xP ^ 3 + A * xP ^ 2 + xP)
    (hQ : B * yQ ^ 2 = xQ ^ 3 + A * xQ ^ 2 + xQ)
    (hXP : XP = xP * ZP)
    (hXQ : XQ = xQ * ZQ)
    (hXm : Xm = (B * (yP + yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2) / (xP - xQ) ^ 2 * Zm)
    (h2 : (2 : K) ≠ 0)
    (hdx : xP - xQ ≠ 0)
    (hZP : ZP ≠ 0)
    (hZQ : ZQ ≠ 0)
    (hZm : Zm ≠ 0)
    (hsMinus : B * (yP + yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2 ≠ 0) :
    let lam : K := (yP - yQ) / (xP - xQ)
    xaddX XP ZP XQ ZQ Zm / xaddZ XP ZP XQ ZQ Xm = B * lam ^ 2 - A - xP - xQ := by
  intro lam
  set sPlus : K := B * (yP - yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2
  set sMinus : K := B * (yP + yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2
  have hprod : sPlus * sMinus = (xP * xQ - 1) ^ 2 * (xP - xQ) ^ 2 :=
    (H2 A B xP yP xQ yQ hP hQ).2
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have hdx2 : (xP - xQ) ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hZP2 : ZP ^ 2 ≠ 0 := pow_ne_zero 2 hZP
  have hZQ2 : ZQ ^ 2 ≠ 0 := pow_ne_zero 2 hZQ
  have hXnum : xaddX XP ZP XQ ZQ Zm = 4 * Zm * ZP ^ 2 * ZQ ^ 2 * (xP * xQ - 1) ^ 2 := by
    dsimp only [xaddX]
    rw [hXP, hXQ]
    ring
  have hZden : xaddZ XP ZP XQ ZQ Xm = 4 * Zm * ZP ^ 2 * ZQ ^ 2 * sMinus := by
    dsimp only [xaddZ]
    rw [hXP, hXQ, hXm]
    have hfactor :
        ((xQ * ZQ - ZQ) * (xP * ZP + ZP) - (xQ * ZQ + ZQ) * (xP * ZP - ZP)) ^ 2 =
          4 * ZP ^ 2 * ZQ ^ 2 * (xP - xQ) ^ 2 := by ring
    rw [hfactor]
    calc
      sMinus / (xP - xQ) ^ 2 * Zm * (4 * ZP ^ 2 * ZQ ^ 2 * (xP - xQ) ^ 2)
        = 4 * Zm * ZP ^ 2 * ZQ ^ 2 * (sMinus / (xP - xQ) ^ 2 * (xP - xQ) ^ 2) := by ring
      _ = 4 * Zm * ZP ^ 2 * ZQ ^ 2 * sMinus := by rw [div_mul_cancel₀ _ hdx2]
  have haff : B * lam ^ 2 - A - xP - xQ = sPlus / (xP - xQ) ^ 2 := by
    dsimp only [lam, sPlus]
    rw [div_pow, eq_div_iff hdx2]
    calc
      (B * ((yP - yQ) ^ 2 / (xP - xQ) ^ 2) - A - xP - xQ) * (xP - xQ) ^ 2
        = B * ((yP - yQ) ^ 2 / (xP - xQ) ^ 2 * (xP - xQ) ^ 2) -
            (A + xP + xQ) * (xP - xQ) ^ 2 := by ring
      _ = B * (yP - yQ) ^ 2 - (A + xP + xQ) * (xP - xQ) ^ 2 := by rw [div_mul_cancel₀ _ hdx2]
  have hC : 4 * Zm * ZP ^ 2 * ZQ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hZm) hZP2) hZQ2
  rw [hXnum, hZden, haff]
  rw [mul_div_mul_left _ _ hC, div_eq_div_iff hsMinus hdx2]
  linear_combination -hprod

end Field

end ECDLP.R373
