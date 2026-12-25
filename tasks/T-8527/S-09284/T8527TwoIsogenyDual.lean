import Mathlib.Tactic

/-!
# T-8527 (ECDLP.R1028.H2): dual 2-isogeny and `phi_hat o phi = [2]`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R1028`.  For `E_{A,B}: y^2 = x^3 + A x^2 + B x` with
`A' = -2A`, `B' = A^2 - 4B`, proves double-dual scaling
`A'' = 4A`, `B'' = 16B`, dual-isogeny curve preservation, and over fields of
characteristic `!= 2` the exact composition identities
`phi_hat(phi(P)) = [2]P` and `phi(phi_hat(Q)) = [2]Q`.
-/

namespace ECDLP.R1028

/-- Forward codomain coefficient `A' = -2A`. -/
def Aforward {R : Type*} [CommRing R] (A : R) : R := -2 * A

/-- Forward codomain coefficient `B' = A^2 - 4B`. -/
def Bforward {R : Type*} [CommRing R] (A B : R) : R := A ^ 2 - 4 * B

/-- Double-dual scaling identities `A'' = 4A` and `B'' = 16B`. -/
theorem double_dual_scaling {R : Type*} [CommRing R] (A B : R) :
    -2 * (-2 * A) = 4 * A ∧
    (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B := by
  constructor <;> ring

/-- Cleared-denominator dual curve-preservation polynomial identity. -/
theorem dual_cleared {R : Type*} [CommRing R] (A B X Y : R)
    (hY : Y ^ 2 = X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) :
    (X * Y * (X ^ 2 - (A ^ 2 - 4 * B))) ^ 2 =
      (Y ^ 2) ^ 3 + 4 * A * X ^ 2 * (Y ^ 2) ^ 2 +
        16 * B * X ^ 4 * Y ^ 2 := by
  calc
    (X * Y * (X ^ 2 - (A ^ 2 - 4 * B))) ^ 2 =
        X ^ 2 * (Y ^ 2) * (X ^ 2 - (A ^ 2 - 4 * B)) ^ 2 := by ring
    _ = X ^ 2 * (X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) *
          (X ^ 2 - (A ^ 2 - 4 * B)) ^ 2 := by rw [hY]
    _ = (Y ^ 2) ^ 3 + 4 * A * X ^ 2 * (Y ^ 2) ^ 2 +
        16 * B * X ^ 4 * Y ^ 2 := by
      rw [hY]
      ring

/-- Field-level dual 2-isogeny curve preservation:
`(Y^2/(4X^2), Y(X^2-B')/(8X^2))` lies on `E_{A,B}`. -/
theorem dual_curve_field {K : Type*} [Field K] (A B X Y : K)
    (h2 : (2 : K) ≠ 0) (hX : X ≠ 0)
    (hY : Y ^ 2 = X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) :
    let U : K := Y ^ 2 / (4 * X ^ 2)
    let V : K := Y * (X ^ 2 - (A ^ 2 - 4 * B)) / (8 * X ^ 2)
    V ^ 2 = U ^ 3 + A * U ^ 2 + B * U := by
  intro U V
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have h : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  dsimp only [U, V]
  field_simp [hX, h4, h8]
  rw [hY]
  ring

/-- Cleared-denominator polynomial certificate for the x-coordinate of
`phi_hat(phi(P))` vs tangent doubling. -/
theorem phi_hat_phi_X_cleared {K : Type*} [Field K] (A B x y lam : K)
    (h2 : (2 : K) ≠ 0)
    (hlam : lam = (3 * x ^ 2 + 2 * A * x + B) / (2 * y))
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    let X : K := y ^ 2 / x ^ 2
    let Y : K := y * (x ^ 2 - B) / x ^ 2
    let U : K := Y ^ 2 / (4 * X ^ 2)
    U = lam ^ 2 - A - 2 * x := by
  intro X Y U
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  dsimp only [X, Y, U]
  rw [hlam]
  field_simp [hx, hy, h2, h4]
  rw [hcurve]
  ring

/-- Field-level `phi_hat(phi(P)) = [2]P`: both coordinates of the composition
agree with tangent doubling, and the doubling abscissa equals
`(x^2-B)^2/(4y^2)`. -/
theorem H2_duplication {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    let X : K := y ^ 2 / x ^ 2
    let Y : K := y * (x ^ 2 - B) / x ^ 2
    let U : K := Y ^ 2 / (4 * X ^ 2)
    let V : K := Y * (X ^ 2 - (A ^ 2 - 4 * B)) / (8 * X ^ 2)
    let lam : K := (3 * x ^ 2 + 2 * A * x + B) / (2 * y)
    let x2 : K := lam ^ 2 - A - 2 * x
    let y2 : K := lam * (x - x2) - y
    U = x2 ∧ V = y2 ∧ x2 = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := by
  intro X Y U V lam x2 y2
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have h : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hU : U = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := by
    dsimp only [X, Y, U]
    field_simp [hx, hy, h4]
  have hXeq : U = x2 := by
    have := phi_hat_phi_X_cleared A B x y lam h2 rfl hx hy hcurve
    simpa only [X, Y, U, lam, x2] using this
  have hy4 : y ^ 4 = (x ^ 3 + A * x ^ 2 + B * x) ^ 2 := by
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (x ^ 3 + A * x ^ 2 + B * x) ^ 2 := by rw [hcurve]
  have hV : V = y2 := by
    dsimp only [V, Y, X, y2, x2, lam]
    field_simp [hx, hy, h2, h4, h8]
    rw [hcurve, hy4]
    ring
  refine ⟨hXeq, hV, ?_⟩
  rw [← hXeq]
  exact hU

/-- Symmetric dual factorization `phi(phi_hat(Q)) = [2]Q` on `E'_{A',B'}`. -/
theorem H2_symmetric {K : Type*} [Field K] (A B X Y : K)
    (h2 : (2 : K) ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) :
    let U : K := Y ^ 2 / (4 * X ^ 2)
    let V : K := Y * (X ^ 2 - (A ^ 2 - 4 * B)) / (8 * X ^ 2)
    let PX : K := V ^ 2 / U ^ 2
    let PY : K := V * (U ^ 2 - B) / U ^ 2
    let lam : K := (3 * X ^ 2 + 2 * (-2 * A) * X + (A ^ 2 - 4 * B)) / (2 * Y)
    let X2 : K := lam ^ 2 - (-2 * A) - 2 * X
    let Y2 : K := lam * (X - X2) - Y
    PX = X2 ∧ PY = Y2 ∧ X2 = (X ^ 2 - (A ^ 2 - 4 * B)) ^ 2 / (4 * Y ^ 2) := by
  intro U V PX PY lam X2 Y2
  have h4 : (4 : K) ≠ 0 := by
    have h : (4 : K) = 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have h : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [h]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hY2 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  have hPX : PX = (X ^ 2 - (A ^ 2 - 4 * B)) ^ 2 / (4 * Y ^ 2) := by
    dsimp only [U, V, PX]
    field_simp [hX, hY, h4, h8]
    ring
  have hY4 : Y ^ 4 = (X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) ^ 2 := by
    calc
      Y ^ 4 = (Y ^ 2) ^ 2 := by ring
      _ = (X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) ^ 2 := by
        rw [hcurve]
  have hXeq : PX = X2 := by
    dsimp only [PX, U, V, X2, lam]
    field_simp [hX, hY, h2, h4, h8]
    rw [hcurve]
    ring
  have hYeq : PY = Y2 := by
    dsimp only [PY, U, V, Y2, X2, lam]
    field_simp [hX, hY, h2, h4, h8]
    rw [hY4, hcurve]
    ring
  refine ⟨hXeq, hYeq, ?_⟩
  rw [← hXeq]
  exact hPX

/-- Field-level `ECDLP.R1028.H2` package combining dual curve preservation
and both composition directions. -/
theorem H2_field {K : Type*} [Field K] (A B x y X Y : K)
    (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : X ≠ 0) (hY : Y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x)
    (hcurve' : Y ^ 2 = X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) :
    (let U : K := Y ^ 2 / (4 * X ^ 2)
     let V : K := Y * (X ^ 2 - (A ^ 2 - 4 * B)) / (8 * X ^ 2)
     V ^ 2 = U ^ 3 + A * U ^ 2 + B * U) ∧
    (let Xp : K := y ^ 2 / x ^ 2
     let Yp : K := y * (x ^ 2 - B) / x ^ 2
     let U : K := Yp ^ 2 / (4 * Xp ^ 2)
     let V : K := Yp * (Xp ^ 2 - (A ^ 2 - 4 * B)) / (8 * Xp ^ 2)
     let lam : K := (3 * x ^ 2 + 2 * A * x + B) / (2 * y)
     let x2 : K := lam ^ 2 - A - 2 * x
     let y2 : K := lam * (x - x2) - y
     U = x2 ∧ V = y2 ∧ x2 = (x ^ 2 - B) ^ 2 / (4 * y ^ 2)) ∧
    (let U : K := Y ^ 2 / (4 * X ^ 2)
     let V : K := Y * (X ^ 2 - (A ^ 2 - 4 * B)) / (8 * X ^ 2)
     let PX : K := V ^ 2 / U ^ 2
     let PY : K := V * (U ^ 2 - B) / U ^ 2
     let lam : K := (3 * X ^ 2 + 2 * (-2 * A) * X + (A ^ 2 - 4 * B)) / (2 * Y)
     let X2 : K := lam ^ 2 - (-2 * A) - 2 * X
     let Y2 : K := lam * (X - X2) - Y
     PX = X2 ∧ PY = Y2 ∧
       X2 = (X ^ 2 - (A ^ 2 - 4 * B)) ^ 2 / (4 * Y ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using dual_curve_field A B X Y h2 hX hcurve'
  · simpa using H2_duplication A B x y h2 hx hy hcurve
  · simpa using H2_symmetric A B X Y h2 hX hY hcurve'

/-- Ring-level `ECDLP.R1028.H2` package. -/
theorem H2 {R : Type*} [CommRing R] (A B X Y : R)
    (hY : Y ^ 2 = X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X) :
    (-2 * (-2 * A) = 4 * A ∧
      (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B) ∧
    ((X * Y * (X ^ 2 - (A ^ 2 - 4 * B))) ^ 2 =
      (Y ^ 2) ^ 3 + 4 * A * X ^ 2 * (Y ^ 2) ^ 2 +
        16 * B * X ^ 4 * Y ^ 2) :=
  ⟨double_dual_scaling A B, dual_cleared A B X Y hY⟩

end ECDLP.R1028
