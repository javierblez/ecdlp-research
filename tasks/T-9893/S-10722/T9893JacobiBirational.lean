import Mathlib.Tactic

/-!
# T-9893 (Wave R1086 Step 3): Exact Two-Sided Birational Equivalence
# `J_{a,d} <-> W_{A,B}` (Short Weierstrass) and Lossless ECDLP Transfer

Self-contained Lean 4 formalization in `namespace ECDLP.R1086` over an arbitrary
field `K` (`[Field K]`) with `(2 : K) != 0` and `(3 : K) != 0`:
- Extended Jacobi quartic: `OnJacobi a d x y : Prop := y^2 = d * x^4 + 2 * a * x^2 + 1`.
- Short Weierstrass model: `OnSW A B X Y : Prop := Y^2 = X^3 + A * X + B`, with
  `swA a d = -4 * (a^2 + 3 * d) / 3` and `swB a d = 16 * a * (a^2 - 9 * d) / 27`.
- Forward birational map `jacToSW_X`, `jacToSW_Y` (via intermediate 2-torsion cubic
  `U = 2*(y + 1 + a*x^2)/x^2`, `X = U - 4*a/3`, `Y = 4*(y + 1 + a*x^2)/x^3`).
- Inverse birational map `swToJac_x`, `swToJac_y` (`U = X + 4*a/3`, `x = 2*U/Y`,
  `y = 2*U^2*(U - 2*a)/Y^2 - 1`).

Proves:
1. Exact discriminant correspondence `4*(swA a d)^3 + 27*(swB a d)^2 = -16*d*(4*a^2 - 4*d)^2`
   and nonsingularity equivalence `4*a^2 - 4*d != 0 <-> 4*(swA a d)^3 + 27*(swB a d)^2 != 0`
   (under `2 != 0`, `3 != 0`, `d != 0`);
2. Forward soundness `OnJacobi -> OnSW`, backward soundness `OnSW -> OnJacobi`,
   both two-sided rational roundtrips `swToJac (jacToSW (x, y)) = (x, y)` and
   `jacToSW (swToJac (X, Y)) = (X, Y)`, and negation-equivariance;
3. Combined target theorem `ECDLP.R1086.H3`;
4. Lossless prime-subgroup ECDLP transfer for any `AddEquiv` group isomorphism
   (`Q = n • P <-> e Q = n • e P` and order preservation `r • P = 0 <-> r • e P = 0`).
-/

namespace ECDLP.R1086

/-- Affine extended Jacobi quartic `J_{a,d} : y^2 = d * x^4 + 2 * a * x^2 + 1`. -/
def OnJacobi {K : Type*} [Field K] (a d x y : K) : Prop :=
  y ^ 2 = d * x ^ 4 + 2 * a * x ^ 2 + 1

/-- Affine short Weierstrass curve `W_{A,B} : Y^2 = X^3 + A * X + B`. -/
def OnSW {K : Type*} [Field K] (A B X Y : K) : Prop :=
  Y ^ 2 = X ^ 3 + A * X + B

/-- Short Weierstrass `A`-coefficient of `W_{a,d}`. -/
def swA {K : Type*} [Field K] (a d : K) : K :=
  -4 * (a ^ 2 + 3 * d) / 3

/-- Short Weierstrass `B`-coefficient of `W_{a,d}`. -/
def swB {K : Type*} [Field K] (a d : K) : K :=
  16 * a * (a ^ 2 - 9 * d) / 27

/-- Forward birational map `X`-coordinate from `J_{a,d}` to `W_{swA a d, swB a d}`. -/
def jacToSW_X {K : Type*} [Field K] (a x y : K) : K :=
  2 * (y + 1 + a * x ^ 2) / x ^ 2 - 4 * a / 3

/-- Forward birational map `Y`-coordinate from `J_{a,d}` to `W_{swA a d, swB a d}`. -/
def jacToSW_Y {K : Type*} [Field K] (a x y : K) : K :=
  4 * (y + 1 + a * x ^ 2) / x ^ 3

/-- Inverse birational map `x`-coordinate from `W_{swA a d, swB a d}` to `J_{a,d}`. -/
def swToJac_x {K : Type*} [Field K] (a X Y : K) : K :=
  2 * (X + 4 * a / 3) / Y

/-- Inverse birational map `y`-coordinate from `W_{swA a d, swB a d}` to `J_{a,d}`. -/
def swToJac_y {K : Type*} [Field K] (a X Y : K) : K :=
  2 * (X + 4 * a / 3) ^ 2 * (X - 2 * a / 3) / Y ^ 2 - 1

/-- Helper: `(27 : K) != 0` from `(3 : K) != 0`. -/
theorem twentyseven_ne_zero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) : (27 : K) ≠ 0 := by
  have : (27 : K) = 3 ^ 3 := by norm_num
  rw [this]
  exact pow_ne_zero 3 h3

/-- 1a. Exact discriminant correspondence:
`4 * (swA a d)^3 + 27 * (swB a d)^2 = -16 * d * (4 * a^2 - 4 * d)^2`. -/
theorem sw_disc_eq {K : Type*} [Field K] (a d : K) (h3 : (3 : K) ≠ 0) :
    4 * (swA a d) ^ 3 + 27 * (swB a d) ^ 2 = -16 * d * (4 * a ^ 2 - 4 * d) ^ 2 := by
  have h27 : (27 : K) ≠ 0 := twentyseven_ne_zero h3
  unfold swA swB
  field_simp [h3, h27]
  ring

/-- 1b. Exact nonsingularity equivalence: for `(2 : K) != 0`, `(3 : K) != 0`, `d != 0`,
`4 * a^2 - 4 * d != 0 <-> 4 * (swA a d)^3 + 27 * (swB a d)^2 != 0`. -/
theorem sw_nonsingular_iff {K : Type*} [Field K] (a d : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hd : d ≠ 0) :
    4 * a ^ 2 - 4 * d ≠ 0 ↔ 4 * (swA a d) ^ 3 + 27 * (swB a d) ^ 2 ≠ 0 := by
  rw [sw_disc_eq a d h3]
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have hn16d : -16 * d ≠ 0 := by
    have hneg : (-16 : K) ≠ 0 := neg_ne_zero.mpr h16
    exact mul_ne_zero hneg hd
  constructor
  · intro h
    exact mul_ne_zero hn16d (pow_ne_zero 2 h)
  · intro h h0
    apply h
    rw [h0]
    ring

/-- Helper: exact equivalence between `OnSW (swA a d) (swB a d) X Y` and the
intermediate 2-torsion cubic in `U = X + 4 * a / 3`. -/
theorem onSW_iff_cubic {K : Type*} [Field K] (a d X Y : K) (h3 : (3 : K) ≠ 0) :
    OnSW (swA a d) (swB a d) X Y ↔
      Y ^ 2 = (X + 4 * a / 3) ^ 3 - 4 * a * (X + 4 * a / 3) ^ 2 +
        4 * (a ^ 2 - d) * (X + 4 * a / 3) := by
  have h27 : (27 : K) ≠ 0 := twentyseven_ne_zero h3
  unfold OnSW swA swB
  have hrhs : X ^ 3 + -4 * (a ^ 2 + 3 * d) / 3 * X + 16 * a * (a ^ 2 - 9 * d) / 27 =
      (X + 4 * a / 3) ^ 3 - 4 * a * (X + 4 * a / 3) ^ 2 +
        4 * (a ^ 2 - d) * (X + 4 * a / 3) := by
    field_simp [h3, h27]
    ring
  rw [hrhs]

/-- 2a. Forward birational map soundness: `OnJacobi a d x y -> x != 0 -> OnSW (swA a d) (swB a d) ...`. -/
theorem jacToSW_sound {K : Type*} [Field K] (a d x y : K)
    (h3 : (3 : K) ≠ 0) (hOn : OnJacobi a d x y) (hx : x ≠ 0) :
    OnSW (swA a d) (swB a d) (jacToSW_X a x y) (jacToSW_Y a x y) := by
  rw [onSW_iff_cubic a d _ _ h3]
  unfold OnJacobi at hOn
  unfold jacToSW_X jacToSW_Y
  have hshift : 2 * (y + 1 + a * x ^ 2) / x ^ 2 - 4 * a / 3 + 4 * a / 3 =
      2 * (y + 1 + a * x ^ 2) / x ^ 2 := by ring
  rw [hshift]
  field_simp [hx]
  linear_combination -8 * (y + 1 + a * x ^ 2) * hOn

/-- 2b. Backward birational map soundness: `OnSW (swA a d) (swB a d) X Y -> Y != 0 -> OnJacobi ...`. -/
theorem swToJac_sound {K : Type*} [Field K] (a d X Y : K)
    (h3 : (3 : K) ≠ 0) (hOn : OnSW (swA a d) (swB a d) X Y) (hY : Y ≠ 0) :
    OnJacobi a d (swToJac_x a X Y) (swToJac_y a X Y) := by
  rw [onSW_iff_cubic a d X Y h3] at hOn
  set U : K := X + 4 * a / 3
  have hsub : X - 2 * a / 3 = U - 2 * a := by
    dsimp only [U]
    field_simp [h3]
    ring
  unfold OnJacobi swToJac_x swToJac_y
  change (2 * U ^ 2 * (X - 2 * a / 3) / Y ^ 2 - 1) ^ 2 =
    d * (2 * U / Y) ^ 4 + 2 * a * (2 * U / Y) ^ 2 + 1
  rw [hsub]
  field_simp [hY]
  have hY4 : Y ^ 4 = (U ^ 3 - 4 * a * U ^ 2 + 4 * (a ^ 2 - d) * U) ^ 2 := by
    calc Y ^ 4 = (Y ^ 2) ^ 2 := by ring
      _ = (U ^ 3 - 4 * a * U ^ 2 + 4 * (a ^ 2 - d) * U) ^ 2 := by rw [hOn]
  rw [show (2 * U ^ 2 * (U - 2 * a) - Y ^ 2) ^ 2 =
      4 * U ^ 4 * (U - 2 * a) ^ 2 - 4 * U ^ 2 * (U - 2 * a) * Y ^ 2 + Y ^ 4 by ring]
  rw [hY4, hOn]
  ring

/-- 2c. Forward-then-inverse roundtrip: `swToJac (jacToSW (x, y)) = (x, y)`. -/
theorem swToJac_jacToSW {K : Type*} [Field K] (a x y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hx : x ≠ 0) (hY : jacToSW_Y a x y ≠ 0) :
    swToJac_x a (jacToSW_X a x y) (jacToSW_Y a x y) = x ∧
    swToJac_y a (jacToSW_X a x y) (jacToSW_Y a x y) = y := by
  have hnum : y + 1 + a * x ^ 2 ≠ 0 := by
    intro h0
    apply hY
    unfold jacToSW_Y
    rw [h0]
    ring
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  constructor
  · unfold swToJac_x jacToSW_X jacToSW_Y
    field_simp [h2, h3, h4, hx, hnum]
    ring
  · unfold swToJac_y jacToSW_X jacToSW_Y
    field_simp [h2, h3, h4, hx, hnum]
    ring

/-- 2d. Inverse-then-forward roundtrip: `jacToSW (swToJac (X, Y)) = (X, Y)`. -/
theorem jacToSW_swToJac {K : Type*} [Field K] (a X Y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hU : X + 4 * a / 3 ≠ 0) (hY : Y ≠ 0) :
    jacToSW_X a (swToJac_x a X Y) (swToJac_y a X Y) = X ∧
    jacToSW_Y a (swToJac_x a X Y) (swToJac_y a X Y) = Y := by
  set U : K := X + 4 * a / 3
  have hsub : X - 2 * a / 3 = U - 2 * a := by
    dsimp only [U]
    field_simp [h3]
    ring
  have hXeq : U - 4 * a / 3 = X := by
    dsimp only [U]
    ring
  constructor
  · unfold jacToSW_X swToJac_x swToJac_y
    change 2 * (2 * U ^ 2 * (X - 2 * a / 3) / Y ^ 2 - 1 + 1 + a * (2 * U / Y) ^ 2) /
      (2 * U / Y) ^ 2 - 4 * a / 3 = X
    rw [hsub, ← hXeq]
    have hcore : 2 * (2 * U ^ 2 * (U - 2 * a) / Y ^ 2 - 1 + 1 + a * (2 * U / Y) ^ 2) /
        (2 * U / Y) ^ 2 = U := by
      field_simp [h2, hU, hY]
      ring
    rw [hcore]
  · unfold jacToSW_Y swToJac_x swToJac_y
    change 4 * (2 * U ^ 2 * (X - 2 * a / 3) / Y ^ 2 - 1 + 1 + a * (2 * U / Y) ^ 2) /
      (2 * U / Y) ^ 3 = Y
    rw [hsub]
    field_simp [h2, hU, hY]
    ring

/-- 2e. Negation-equivariance: `-(x, y) = (-x, y)` on `J_{a,d}` corresponds to `-(X, Y) = (X, -Y)` on `W_{A,B}`. -/
theorem jacToSW_neg {K : Type*} [Field K] (a x y : K) :
    jacToSW_X a (-x) y = jacToSW_X a x y ∧
    jacToSW_Y a (-x) y = -jacToSW_Y a x y := by
  unfold jacToSW_X jacToSW_Y
  exact ⟨by ring, by ring⟩

theorem swToJac_neg {K : Type*} [Field K] (a X Y : K) :
    swToJac_x a X (-Y) = -swToJac_x a X Y ∧
    swToJac_y a X (-Y) = swToJac_y a X Y := by
  unfold swToJac_x swToJac_y
  exact ⟨by ring, by ring⟩

/-- 3. Combined target theorem `ECDLP.R1086.H3`: exact two-sided birational equivalence,
discriminant correspondence, and nonsingularity equivalence between `J_{a,d}` and `W_{swA a d, swB a d}`. -/
theorem H3 {K : Type*} [Field K] (a d : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hd : d ≠ 0) :
    (4 * (swA a d) ^ 3 + 27 * (swB a d) ^ 2 = -16 * d * (4 * a ^ 2 - 4 * d) ^ 2) ∧
    (4 * a ^ 2 - 4 * d ≠ 0 ↔ 4 * (swA a d) ^ 3 + 27 * (swB a d) ^ 2 ≠ 0) ∧
    (∀ x y : K, OnJacobi a d x y → x ≠ 0 →
      OnSW (swA a d) (swB a d) (jacToSW_X a x y) (jacToSW_Y a x y)) ∧
    (∀ x y : K, OnJacobi a d x y → x ≠ 0 → jacToSW_Y a x y ≠ 0 →
      swToJac_x a (jacToSW_X a x y) (jacToSW_Y a x y) = x ∧
      swToJac_y a (jacToSW_X a x y) (jacToSW_Y a x y) = y) ∧
    (∀ X Y : K, OnSW (swA a d) (swB a d) X Y → Y ≠ 0 →
      OnJacobi a d (swToJac_x a X Y) (swToJac_y a X Y)) ∧
    (∀ X Y : K, OnSW (swA a d) (swB a d) X Y → X + 4 * a / 3 ≠ 0 → Y ≠ 0 →
      jacToSW_X a (swToJac_x a X Y) (swToJac_y a X Y) = X ∧
      jacToSW_Y a (swToJac_x a X Y) (swToJac_y a X Y) = Y) :=
  ⟨sw_disc_eq a d h3,
   sw_nonsingular_iff a d h2 h3 hd,
   fun x y hOn hx => jacToSW_sound a d x y h3 hOn hx,
   fun x y _ hx hY => swToJac_jacToSW a x y h2 h3 hx hY,
   fun X Y hOn hY => swToJac_sound a d X Y h3 hOn hY,
   fun X Y _ hU hY => jacToSW_swToJac a X Y h2 h3 hU hY⟩

/-- 4a. Lossless ECDLP transfer across any additive group isomorphism `e : G1 ≃+ G2`:
`Q = n • P <-> e Q = n • e P` for all `n : ℕ`. -/
theorem ecdlp_transfer_iff {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (e : G1 ≃+ G2) (P Q : G1) (n : ℕ) :
    Q = n • P ↔ e Q = n • e P := by
  rw [← map_nsmul e n P]
  exact e.injective.eq_iff.symm

/-- 4b. Subgroup-order preservation across `e : G1 ≃+ G2`: `r • P = 0 <-> r • e P = 0`. -/
theorem subgroup_order_transfer_iff {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (e : G1 ≃+ G2) (P : G1) (r : ℕ) :
    r • P = 0 ↔ r • e P = 0 := by
  rw [← map_nsmul e r P, ← map_zero e]
  exact e.injective.eq_iff.symm

end ECDLP.R1086
