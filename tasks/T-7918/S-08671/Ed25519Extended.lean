import Mathlib

/-!
# T-7918 (Twisted-Edwards.2 / R991): Lean 4 Formalization of Hisil–Wong–Carter–Dawson
# Extended Coordinates `(X : Y : Z : T)` on `a = -1` Twisted Edwards Curves (Ed25519)

Standalone sorry-free Lean 4 + Mathlib formalization (zero custom axioms,
zero `native_decide`, `#` commands, or syntax extensions) proving:
1. `hwcd_add_preserves_xy_eq_zt`: HWCD unified addition (`a = -1`) identically
   satisfies `X3 * Y3 = Z3 * T3`.
2. `hwcd_add_agrees_affine`: whenever `X_i * Y_i = Z_i * T_i` (`Z_i ≠ 0`),
   `(X3 / Z3, Y3 / Z3)` equals the affine `a = -1` twisted Edwards sum
   `((x1*y2 + y1*x2)/(1 + d*x1*x2*y1*y2), (y1*y2 + x1*x2)/(1 - d*x1*x2*y1*y2))`.
3. `hwcd_add_edge_cases`: exact algebraic verification of `O + O`, `O + P`,
   `P + O`, and `P + (-P)` in extended coordinates (`O = (0, 1, 1, 0)`).
4. `hwcd_dbl_preserves_xy_eq_zt` and `hwcd_dbl_agrees_affine`: dedicated
   `a = -1` HWCD doubling preserves `X3 * Y3 = Z3 * T3` and equals the
   simplified affine doubling formula `(2*x*y/(y^2 - x^2), (x^2 + y^2)/(2 - y^2 + x^2))`.
5. `ed25519_basepoint_u_eq_9`: exact birational map `u = (1 + y)/(1 - y)` sends
   `y = 4 / 5` to `u = 9` in any field with `char ≠ 5` (Ed25519 `B ↦ Curve25519 G`).
-/

namespace Ed25519Extended

/-- Extended twisted Edwards point `(X, Y, Z, T)` satisfying `X * Y = Z * T`. -/
abbrev ExtPt (R : Type*) := R × R × R × R

/-- Neutral point `O = (0 : 1 : 1 : 0)` in extended coordinates. -/
def extZero {R : Type*} [CommRing R] : ExtPt R := (0, 1, 1, 0)

/-- Extended negation `(-X : Y : Z : -T)`. -/
def extNeg {R : Type*} [CommRing R] (P : ExtPt R) : ExtPt R :=
  (-P.1, P.2.1, P.2.2.1, -P.2.2.2)

/-- HWCD complete unified extended addition for `a = -1` (`k = 2 * d`):
`A = (Y1-X1)(Y2-X2)`, `B = (Y1+X1)(Y2+X2)`, `C = 2*d*T1*T2`, `D = 2*Z1*Z2`,
`E = B - A`, `F = D - C`, `G = D + C`, `H = B + A`,
`(X3, Y3, Z3, T3) = (E*F, G*H, F*G, E*H)`. -/
def hwcdAdd {R : Type*} [CommRing R] (d : R) (P Q : ExtPt R) : ExtPt R :=
  let (X1, Y1, Z1, T1) := P
  let (X2, Y2, Z2, T2) := Q
  let A := (Y1 - X1) * (Y2 - X2)
  let B := (Y1 + X1) * (Y2 + X2)
  let C := 2 * d * T1 * T2
  let D := 2 * Z1 * Z2
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  (E * F, G * H, F * G, E * H)

/-- Dedicated HWCD extended doubling for `a = -1`:
`A = X^2`, `B = Y^2`, `C = 2*Z^2`, `D = -A`, `E = (X+Y)^2 - A - B`,
`G = D + B`, `F = G - C`, `H = D - B`,
`(X3, Y3, Z3, T3) = (E*F, G*H, F*G, E*H)`. -/
def hwcdDbl {R : Type*} [CommRing R] (P : ExtPt R) : ExtPt R :=
  let (X1, Y1, Z1, _) := P
  let A := X1 ^ 2
  let B := Y1 ^ 2
  let C := 2 * Z1 ^ 2
  let D := -A
  let E := (X1 + Y1) ^ 2 - A - B
  let G := D + B
  let F := G - C
  let H := D - B
  (E * F, G * H, F * G, E * H)

section RingIdentities

variable {R : Type*} [CommRing R]

/-- **HWCD addition preserves the extended invariant `X * Y = Z * T` identically**. -/
theorem hwcd_add_preserves_xy_eq_zt (d : R) (P Q : ExtPt R) :
    let S := hwcdAdd d P Q
    S.1 * S.2.1 = S.2.2.1 * S.2.2.2 := by
  rcases P with ⟨X1, Y1, Z1, T1⟩
  rcases Q with ⟨X2, Y2, Z2, T2⟩
  dsimp only [hwcdAdd]
  ring

/-- **HWCD addition is exactly commutative**. -/
theorem hwcd_add_comm (d : R) (P Q : ExtPt R) :
    hwcdAdd d P Q = hwcdAdd d Q P := by
  rcases P with ⟨X1, Y1, Z1, T1⟩
  rcases Q with ⟨X2, Y2, Z2, T2⟩
  dsimp only [hwcdAdd]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- **HWCD doubling preserves the extended invariant `X * Y = Z * T` identically**. -/
theorem hwcd_dbl_preserves_xy_eq_zt (P : ExtPt R) :
    let S := hwcdDbl P
    S.1 * S.2.1 = S.2.2.1 * S.2.2.2 := by
  rcases P with ⟨X1, Y1, Z1, T1⟩
  dsimp only [hwcdDbl]
  ring

/-- **HWCD edge cases (`O + O`, `O + P`, `P + O`, `P + (-P)`)**:
1. `hwcdAdd d O O = (0, 4, 4, 0)` (projectively `O`);
2. `hwcdAdd d O P = (4*Z*X, 4*Z*Y, 4*Z^2, 4*X*Y)` (projectively `P`);
3. `hwcdAdd d P (-P)` has `X3 = 0`, `T3 = 0`, and when `P` lies on
   `-X^2 + Y^2 = Z^2 + d*T^2`, satisfies `Y3 = Z3` (projectively `O`). -/
theorem hwcd_add_edge_cases (d X Y Z T : R)
    (hon : -X ^ 2 + Y ^ 2 = Z ^ 2 + d * T ^ 2) :
    hwcdAdd d (extZero (R := R)) extZero = (0, 4, 4, 0) ∧
    hwcdAdd d extZero (X, Y, Z, T) = (4 * Z * X, 4 * Z * Y, 4 * Z ^ 2, 4 * X * Y) ∧
    (hwcdAdd d (X, Y, Z, T) (extNeg (X, Y, Z, T))).1 = 0 ∧
    (hwcdAdd d (X, Y, Z, T) (extNeg (X, Y, Z, T))).2.2.2 = 0 ∧
    (hwcdAdd d (X, Y, Z, T) (extNeg (X, Y, Z, T))).2.1 =
      (hwcdAdd d (X, Y, Z, T) (extNeg (X, Y, Z, T))).2.2.1 := by
  dsimp only [hwcdAdd, extZero, extNeg]
  refine ⟨?_, ?_, by ring, by ring, ?_⟩
  · refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · linear_combination 4 * (Z ^ 2 - d * T ^ 2) * hon

end RingIdentities

section FieldEquivalence

variable {F : Type*} [Field F]

/-- **HWCD extended addition matches affine `a = -1` twisted Edwards addition**:
if `X_i = x_i * Z_i`, `Y_i = y_i * Z_i`, `T_i = x_i * y_i * Z_i` (`Z_i ≠ 0`)
and denominators `1 ± d * x1 * x2 * y1 * y2 ≠ 0` (`char ≠ 2`), then
`(X3 / Z3, Y3 / Z3)` equals the affine twisted Edwards sum. -/
theorem hwcd_add_agrees_affine (d x1 y1 Z1 x2 y2 Z2 : F)
    (h2 : (2 : F) ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hDp : 1 + d * x1 * x2 * y1 * y2 ≠ 0)
    (hDm : 1 - d * x1 * x2 * y1 * y2 ≠ 0) :
    let P : ExtPt F := (x1 * Z1, y1 * Z1, Z1, x1 * y1 * Z1)
    let Q : ExtPt F := (x2 * Z2, y2 * Z2, Z2, x2 * y2 * Z2)
    let S := hwcdAdd d P Q
    S.2.2.1 ≠ 0 ∧
    S.1 / S.2.2.1 = (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2) ∧
    S.2.1 / S.2.2.1 = (y1 * y2 + x1 * x2) / (1 - d * x1 * x2 * y1 * y2) := by
  dsimp only [hwcdAdd]
  have hZ3_eq :
      (2 * Z1 * Z2 - 2 * d * (x1 * y1 * Z1) * (x2 * y2 * Z2)) *
        (2 * Z1 * Z2 + 2 * d * (x1 * y1 * Z1) * (x2 * y2 * Z2)) =
      4 * Z1 ^ 2 * Z2 ^ 2 * (1 - d * x1 * x2 * y1 * y2) * (1 + d * x1 * x2 * y1 * y2) := by
    ring
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hZ3_ne :
      (2 * Z1 * Z2 - 2 * d * (x1 * y1 * Z1) * (x2 * y2 * Z2)) *
        (2 * Z1 * Z2 + 2 * d * (x1 * y1 * Z1) * (x2 * y2 * Z2)) ≠ 0 := by
    rw [hZ3_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hZ1))
      (pow_ne_zero 2 hZ2)) hDm) hDp
  refine ⟨hZ3_ne, ?_, ?_⟩
  · rw [div_eq_div_iff hZ3_ne hDp]
    ring
  · rw [div_eq_div_iff hZ3_ne hDm]
    ring

/-- **Dedicated HWCD `a = -1` doubling matches simplified affine doubling**:
if `X = x * Z`, `Y = y * Z` (`Z ≠ 0`), `y^2 - x^2 ≠ 0`, and `2 - (y^2 - x^2) ≠ 0`,
then `(X3 / Z3, Y3 / Z3)` equals `(2*x*y/(y^2 - x^2), (x^2 + y^2)/(2 - y^2 + x^2))`. -/
theorem hwcd_dbl_agrees_affine (x y Z T : F)
    (hZ : Z ≠ 0) (hSp : y ^ 2 - x ^ 2 ≠ 0) (hSm : 2 - y ^ 2 + x ^ 2 ≠ 0) :
    let S := hwcdDbl (x * Z, y * Z, Z, T)
    S.2.2.1 ≠ 0 ∧
    S.1 / S.2.2.1 = (2 * x * y) / (y ^ 2 - x ^ 2) ∧
    S.2.1 / S.2.2.1 = (x ^ 2 + y ^ 2) / (2 - y ^ 2 + x ^ 2) := by
  dsimp only [hwcdDbl]
  have hZ3_eq :
      (-(x * Z) ^ 2 + (y * Z) ^ 2 - 2 * Z ^ 2) * (-(x * Z) ^ 2 + (y * Z) ^ 2) =
      -(Z ^ 4 * (2 - y ^ 2 + x ^ 2) * (y ^ 2 - x ^ 2)) := by
    ring
  have hZ3_ne :
      (-(x * Z) ^ 2 + (y * Z) ^ 2 - 2 * Z ^ 2) * (-(x * Z) ^ 2 + (y * Z) ^ 2) ≠ 0 := by
    rw [hZ3_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hZ) hSm) hSp)
  refine ⟨hZ3_ne, ?_, ?_⟩
  · rw [div_eq_div_iff hZ3_ne hSp]
    ring
  · rw [div_eq_div_iff hZ3_ne hSm]
    ring

/-- **RFC 8032 Ed25519 basepoint maps to Curve25519 basepoint `u = 9`**:
in any field with `(5 : F) ≠ 0`, `y = 4 / 5` satisfies `1 - y ≠ 0` and
`(1 + y) / (1 - y) = 9`. -/
theorem ed25519_basepoint_u_eq_9 (h5 : (5 : F) ≠ 0) :
    let y : F := 4 / 5
    1 - y ≠ 0 ∧ (1 + y) / (1 - y) = 9 := by
  dsimp only
  have h1y : (1 : F) - 4 / 5 ≠ 0 := by
    have : (1 : F) - 4 / 5 = 1 / 5 := by field_simp [h5]; norm_num
    rw [this]
    exact div_ne_zero one_ne_zero h5
  refine ⟨h1y, ?_⟩
  rw [div_eq_iff h1y]
  field_simp [h5]
  norm_num

end FieldEquivalence

end Ed25519Extended
