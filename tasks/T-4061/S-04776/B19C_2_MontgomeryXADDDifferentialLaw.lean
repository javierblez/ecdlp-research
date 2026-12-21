import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B19C_2

/-- Montgomery (1987) 4M+2S `x`-only differential addition `xADD(P, Q, P - Q)`. -/
def montXADD {R : Type*} [CommRing R] (X1 Z1 X2 Z2 Xd Zd : R) : R × R :=
  let DA := (X1 - Z1) * (X2 + Z2)
  let CB := (X1 + Z1) * (X2 - Z2)
  (Zd * (DA + CB) ^ 2, Xd * (DA - CB) ^ 2)

/-- Projective `4M + 2S` `xADD` algebraic identity, symmetry `P ↔ Q`, and projective homogeneity
    over ANY `CommRing R`. -/
theorem montXADD_identity_symm_homog {R : Type*} [CommRing R]
    (X1 Z1 X2 Z2 Xd Zd s : R) :
    (montXADD X1 Z1 X2 Z2 Xd Zd = (4 * Zd * (X1 * X2 - Z1 * Z2) ^ 2, 4 * Xd * (X1 * Z2 - X2 * Z1) ^ 2)) ∧
    (montXADD X2 Z2 X1 Z1 Xd Zd = montXADD X1 Z1 X2 Z2 Xd Zd) ∧
    (montXADD (s * X1) (s * Z1) X2 Z2 Xd Zd =
      (s ^ 2 * (montXADD X1 Z1 X2 Z2 Xd Zd).1, s ^ 2 * (montXADD X1 Z1 X2 Z2 Xd Zd).2)) := by
  unfold montXADD
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext <;> ring
  · apply Prod.ext <;> ring
  · apply Prod.ext <;> ring

/-- Fundamental Montgomery (1987) Differential Product Law over ANY field `F`:
    on ANY Montgomery curve `B*y^2 = x^3 + A*x^2 + x`, for ANY two points `(x1, y1)` and `(x2, y2)`
    with `x1 ≠ x2`, the `x`-coordinates of `P + Q` and `P - Q` satisfy
    `x(P + Q) * x(P - Q) = (x1 * x2 - 1)^2 / (x1 - x2)^2` (completely independent of `A, B, y1, y2`!),
    justifying `x`-only ladder arithmetic for Curve25519 and Curve448! -/
theorem montgomery_affine_diff_product_law {F : Type*} [Field F] (A B x1 y1 x2 y2 : F)
    (h1 : B * y1 ^ 2 = x1 ^ 3 + A * x1 ^ 2 + x1)
    (h2 : B * y2 ^ 2 = x2 ^ 3 + A * x2 ^ 2 + x2)
    (hne : x1 - x2 ≠ 0) :
    let xAdd := B * ((y2 - y1) / (x2 - x1)) ^ 2 - A - x1 - x2
    let xSub := B * ((y2 + y1) / (x2 - x1)) ^ 2 - A - x1 - x2
    xAdd * xSub = (x1 * x2 - 1) ^ 2 / (x1 - x2) ^ 2 := by
  dsimp only
  have hne2 : x2 - x1 ≠ 0 := by
    intro h0
    exact hne (by calc x1 - x2 = -(x2 - x1) := by ring
      _ = -0 := by rw [h0]
      _ = 0 := by ring)
  have hx12 : (x2 - x1) ^ 2 = (x1 - x2) ^ 2 := by ring
  -- Write cleared-denominator numerators N_add = xAdd * (x2 - x1)^2, N_sub = xSub * (x2 - x1)^2:
  have hprod :
      (B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) *
      (B * (y2 + y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) =
      (x1 * x2 - 1) ^ 2 * (x1 - x2) ^ 2 := by
    calc (B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) *
          (B * (y2 + y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2)
        = (B * y2 ^ 2 + B * y1 ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) ^ 2 -
          4 * (B * y1 ^ 2) * (B * y2 ^ 2) := by ring
      _ = ((x2 ^ 3 + A * x2 ^ 2 + x2) + (x1 ^ 3 + A * x1 ^ 2 + x1) -
            (A + x1 + x2) * (x2 - x1) ^ 2) ^ 2 -
          4 * (x1 ^ 3 + A * x1 ^ 2 + x1) * (x2 ^ 3 + A * x2 ^ 2 + x2) := by rw [h1, h2]
      _ = (x1 * x2 - 1) ^ 2 * (x1 - x2) ^ 2 := by ring
  field_simp
  calc (B * (y2 - y1) ^ 2 - (x2 - x1) ^ 2 * A - x1 * (x2 - x1) ^ 2 - x2 * (x2 - x1) ^ 2) *
        (B * (y2 + y1) ^ 2 - (x2 - x1) ^ 2 * A - x1 * (x2 - x1) ^ 2 - x2 * (x2 - x1) ^ 2) *
        (x1 - x2) ^ 2
      = ((B * (y2 - y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2) *
          (B * (y2 + y1) ^ 2 - (A + x1 + x2) * (x2 - x1) ^ 2)) * (x1 - x2) ^ 2 := by ring
    _ = ((x1 * x2 - 1) ^ 2 * (x1 - x2) ^ 2) * (x1 - x2) ^ 2 := by rw [hprod]
    _ = (x2 - x1) ^ 4 * (x2 * x1 - 1) ^ 2 := by ring

end B19C_2
