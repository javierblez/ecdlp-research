import Mathlib.Tactic

/-!
# Complete Exception-Free Addition (Renes-Costello-Batina Algorithm 7) on j = 0 Elliptic Curves

This module formalizes the exact completeness theorem for Renes-Costello-Batina (RCB)
Algorithm 7 on j = 0 elliptic curves `E_b / K : Y^2 * Z = X^3 + b * Z^3` over any field `K`
with `char(K) ≠ 2`:

  `rcbAdd` is exception-free on all pairs of projective points `(P1, P2) ∈ E_b(K)^2`
  if and only if `E_b(K)` has no rational 2-torsion point (`∀ u : K, u^3 + b ≠ 0`).

We also formalize:
- exact equivalence between the straight-line 12M + 2m_{3b} Algorithm 7 steps and the
  polynomial RCB formulas,
- affine correctness `(X3 / Z3, Y3 / Z3) = P1 + P2` for distinct `x1 ≠ x2`,
- exact algebraic vanishing of `(X3, Y3, Z3)` on all 2-torsion failure modes:
  `O + T = (0, 0, 0)`, `T1 + T2 = (0, 0, 0)` for distinct 2-torsion points, and
  generic affine pairs with `P1 - P2 ∈ E_b[2](K) \ {O}`,
- non-vanishing on 2-torsion doubling `T + T = (0, -27 b^2, 0)` and 4-torsion inverse
  obstruction `(x^4 - 8 b x)^3 + b (4 y^2)^3 = Y3(P, -P)^2`.
-/

namespace ECDLP.R366J0

/-- Projective X-coordinate of Renes-Costello-Batina Algorithm 7 for j = 0 curves. -/
def rcbAddX {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2) -
    3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)

/-- Projective Y-coordinate of Renes-Costello-Batina Algorithm 7 for j = 0 curves. -/
def rcbAddY {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
    9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)

/-- Projective Z-coordinate of Renes-Costello-Batina Algorithm 7 for j = 0 curves. -/
def rcbAddZ {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Z2 + Y2 * Z1) * (Y1 * Y2 + 3 * b * Z1 * Z2) +
    3 * X1 * X2 * (X1 * Y2 + X2 * Y1)

/-- Full projective output tuple of RCB complete addition for j = 0 curves. -/
def rcbAdd {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  (rcbAddX b X1 Y1 Z1 X2 Y2 Z2,
   rcbAddY b X1 Y1 Z1 X2 Y2 Z2,
   rcbAddZ b X1 Y1 Z1 X2 Y2 Z2)

/-- Straight-line 12M + 2m_{3b} Renes-Costello-Batina Algorithm 7 (branch-free). -/
def rcbAlg7 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let y3a := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t0a := (t0 + t0) + t0
  let t2a := b3 * t2
  let z3a := t1 + t2a
  let t1a := t1 - t2a
  let y3b := b3 * y3a
  let x3 := t3 * t1a - t4 * y3b
  let y3 := t1a * z3a + y3b * t0a
  let z3 := z3a * t4 + t0a * t3
  (x3, y3, z3)

/-- Predicate that `(X : Y : Z)` is a valid projective point on `Y^2 * Z = X^3 + b * Z^3`. -/
def OnJ0Curve {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y ^ 2 * Z = X ^ 3 + b * Z ^ 3 ∧ (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0)

theorem rcb_alg7_eq {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd b X1 Y1 Z1 X2 Y2 Z2 := by
  simp only [rcbAlg7, rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem rcb_add_comm {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAdd b X1 Y1 Z1 X2 Y2 Z2 = rcbAdd b X2 Y2 Z2 X1 Y1 Z1 := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem rcb_add_scale {R : Type*} [CommRing R] (b s t X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAdd b (s * X1) (s * Y1) (s * Z1) (t * X2) (t * Y2) (t * Z2) =
      (s ^ 2 * t ^ 2 * rcbAddX b X1 Y1 Z1 X2 Y2 Z2,
       s ^ 2 * t ^ 2 * rcbAddY b X1 Y1 Z1 X2 Y2 Z2,
       s ^ 2 * t ^ 2 * rcbAddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem rcb_zero_zero {R : Type*} [CommRing R] (b : R) :
    rcbAdd b 0 1 0 0 1 0 = (0, 1, 0) := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem rcb_zero_left {R : Type*} [CommRing R] (b Y1 X2 Y2 Z2 : R) :
    rcbAdd b 0 Y1 0 X2 Y2 Z2 = (Y1 ^ 2 * Y2 * X2, Y1 ^ 2 * Y2 ^ 2, Y1 ^ 2 * Y2 * Z2) := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Failure mode 1: adding the identity O = (0 : 1 : 0) to any 2-torsion point T = (x0 : 0 : 1)
    always produces the invalid projective triple (0, 0, 0). -/
theorem rcb_zero_left_2torsion_vanishes {R : Type*} [CommRing R] (b x0 : R) :
    rcbAdd b 0 1 0 x0 0 1 = (0, 0, 0) := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Failure mode 2: adding any two distinct 2-torsion points T1 = (x1 : 0 : 1) and
    T2 = (x2 : 0 : 1) on E_b yields (0, 0, 0). -/
theorem rcb_two_distinct_2torsion_vanishes {R : Type*} [CommRing R] [IsDomain R]
    (b x1 x2 : R) (h1 : x1 ^ 3 + b = 0) (h2 : x2 ^ 3 + b = 0) (hne : x1 ≠ x2) :
    rcbAdd b x1 0 1 x2 0 1 = (0, 0, 0) := by
  have hsub : (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2) = 0 := by
    linear_combination h1 - h2
  have hquad : x1 ^ 2 + x1 * x2 + x2 ^ 2 = 0 :=
    (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination 9 * b * x1 * hquad - 9 * b * h1

/-- Doubling a 2-torsion point T = (x0 : 0 : 1) yields projective O = (0 : -27 b^2 : 0),
    not (0, 0, 0) when 3 * b ≠ 0. -/
theorem rcb_double_2torsion_is_zero {R : Type*} [CommRing R] (b x0 : R) (h : x0 ^ 3 + b = 0) :
    rcbAdd b x0 0 1 x0 0 1 = (0, -27 * b ^ 2, 0) := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination 18 * b * h

/-- Exact doubling specialization of RCB Algorithm 7 on affine points `(x, y, 1)`. -/
theorem rcb_double_affine {R : Type*} [CommRing R] (b x y : R) (h : y ^ 2 = x ^ 3 + b) :
    rcbAdd b x y 1 x y 1 =
      (2 * x * y * (y ^ 2 - 9 * b), y ^ 4 + 18 * b * y ^ 2 - 27 * b ^ 2, 8 * y ^ 3) := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination -18 * b * h
  · linear_combination -6 * y * h

/-- Exact inverse addition `P + (-P)` on affine points `(x, y, 1)` produces
    `(0, f_4(b, x), 0)` where `f_4(b, x) = x^6 + 20 b x^3 - 8 b^2` is the 4-torsion factor. -/
theorem rcb_neg_affine {R : Type*} [CommRing R] (b x y : R) (h : y ^ 2 = x ^ 3 + b) :
    rcbAdd b x y 1 x (-y) 1 = (0, x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2, 0) := by
  simp only [rcbAdd, rcbAddX, rcbAddY, rcbAddZ, Prod.mk.injEq]
  refine ⟨by ring, ?_, by ring⟩
  linear_combination (y ^ 2 + x ^ 3 + b) * h

/-- Key 4-torsion-to-2-torsion identity: if `P + (-P)` vanishes (`Y3 = 0`), then
    `x([2]P) = (x^4 - 8 b x) / (4 y^2)` is a root of `u^3 + b = 0`. -/
theorem rcb_neg_4torsion_sq {R : Type*} [CommRing R] (b x y : R) (h : y ^ 2 = x ^ 3 + b) :
    (x ^ 4 - 8 * b * x) ^ 3 + b * (4 * y ^ 2) ^ 3 =
      (rcbAddY b x y 1 x (-y) 1) ^ 2 := by
  have hY : rcbAddY b x y 1 x (-y) 1 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
    have := rcb_neg_affine b x y h
    simp only [rcbAdd, Prod.mk.injEq] at this
    exact this.2.1
  rw [hY, h]
  ring

/-- Exact identity linking `Z3(P1, P2)` to `-y(P1 - P2) * (x1 - x2)^3` on affine points. -/
theorem rcb_z3_eq_neg_ny_diff {R : Type*} [CommRing R] (b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    rcbAddZ b x1 y1 1 x2 y2 1 =
      -((y1 + y2) * (x1 * (x1 - x2) ^ 2 - ((y1 + y2) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) -
        y1 * (x1 - x2) ^ 3) := by
  simp only [rcbAddZ]
  linear_combination (-y1 - 2 * y2) * h1 + (-2 * y1 - y2) * h2

/-- Exact polynomial identity linking `X3(P1, P2)` to `Z3(P1, P2) * x(P1 + P2)`. -/
theorem rcb_affine_correct_x {R : Type*} [CommRing R] (b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    (x1 - x2) ^ 2 * rcbAddX b x1 y1 1 x2 y2 1 =
      rcbAddZ b x1 y1 1 x2 y2 1 *
        ((y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) := by
  simp only [rcbAddX, rcbAddZ]
  linear_combination
    (2 * y2 * b + y2 ^ 3 + 2 * x2 ^ 3 * y2 - 3 * y1 * b + y1 * y2 ^ 2 - y1 ^ 2 * y2 +
      3 * x1 * x2 ^ 2 * y2 - 3 * x1 * y1 * x2 ^ 2 - 3 * x1 ^ 2 * x2 * y2) * h1 +
    (-2 * y2 * b + 3 * y1 * b - y1 * y2 ^ 2 - 3 * x1 * y1 * x2 ^ 2 - 3 * x1 ^ 2 * x2 * y2 +
      3 * x1 ^ 2 * y1 * x2 + x1 ^ 3 * y2 + 3 * x1 ^ 3 * y1) * h2

/-- Exact polynomial identity linking `Y3(P1, P2)` to `Z3(P1, P2) * y(P1 + P2)`. -/
theorem rcb_affine_correct_y {R : Type*} [CommRing R] (b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    (x1 - x2) ^ 3 * rcbAddY b x1 y1 1 x2 y2 1 =
      rcbAddZ b x1 y1 1 x2 y2 1 *
        ((y1 - y2) * (x1 * (x1 - x2) ^ 2 - ((y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) -
          y1 * (x1 - x2) ^ 3) := by
  simp only [rcbAddY, rcbAddZ]
  linear_combination
    (3 * b ^ 2 - 2 * y2 ^ 2 * b + 2 * y2 ^ 4 - 6 * x2 ^ 3 * b - 2 * x2 ^ 3 * y2 ^ 2 -
      5 * y1 * y2 * b - 2 * y1 * x2 ^ 3 * y2 + 3 * y1 ^ 2 * b - 2 * y1 ^ 2 * y2 ^ 2 +
      y1 ^ 3 * y2 + 12 * x1 * x2 ^ 2 * b + 15 * x1 * x2 ^ 2 * y2 ^ 2 - 6 * x1 * x2 ^ 5 -
      6 * x1 * y1 * x2 ^ 2 * y2 + 3 * x1 * y1 ^ 2 * x2 ^ 2 - 15 * x1 ^ 2 * x2 * y2 ^ 2 +
      9 * x1 ^ 2 * x2 ^ 4 + 3 * x1 ^ 2 * y1 * x2 * y2) * h1 +
    (-3 * b ^ 2 - y2 ^ 2 * b + 5 * y1 * y2 * b - y1 * y2 ^ 3 + 15 * x1 * x2 ^ 2 * b -
      3 * x1 * y1 * x2 ^ 2 * y2 - 27 * x1 ^ 2 * x2 * b - 3 * x1 ^ 2 * x2 * y2 ^ 2 +
      6 * x1 ^ 2 * y1 * x2 * y2 + 6 * x1 ^ 3 * b + 2 * x1 ^ 3 * y2 ^ 2 +
      2 * x1 ^ 3 * y1 * y2 + 6 * x1 ^ 4 * x2 ^ 2 - 9 * x1 ^ 5 * x2) * h2

/-- Failure mode 3: for distinct affine points `x1 ≠ x2`, whenever `Z3 = 0`
    (equivalently `y(P1 - P2) = 0`, i.e., `P1 - P2 ∈ E_b[2] \ {O}`), the entire
    projective output `(X3, Y3, Z3)` collapses to `(0, 0, 0)`. -/
theorem rcb_affine_diff_2torsion_vanishes {R : Type*} [CommRing R] [IsDomain R]
    (b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (hne : x1 ≠ x2) (hz : rcbAddZ b x1 y1 1 x2 y2 1 = 0) :
    rcbAdd b x1 y1 1 x2 y2 1 = (0, 0, 0) := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have hx0 : (x1 - x2) ^ 2 * rcbAddX b x1 y1 1 x2 y2 1 = 0 := by
    rw [rcb_affine_correct_x b x1 y1 x2 y2 h1 h2, hz, zero_mul]
  have hy0 : (x1 - x2) ^ 3 * rcbAddY b x1 y1 1 x2 y2 1 = 0 := by
    rw [rcb_affine_correct_y b x1 y1 x2 y2 h1 h2, hz, zero_mul]
  have hX : rcbAddX b x1 y1 1 x2 y2 1 = 0 :=
    (mul_eq_zero.mp hx0).resolve_left (pow_ne_zero 2 hd)
  have hY : rcbAddY b x1 y1 1 x2 y2 1 = 0 :=
    (mul_eq_zero.mp hy0).resolve_left (pow_ne_zero 3 hd)
  simp only [rcbAdd, hX, hY, hz]

/-- Cubic interpolation identity proving `P1 - P2` lies on `y^2 = x^3 + b`. -/
theorem diff_point_on_curve {K : Type*} [Field K] (b x1 y1 x2 y2 L xd yd : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) (hne : x1 ≠ x2)
    (hLdef : L = (y1 + y2) / (x1 - x2))
    (hxddef : xd = L ^ 2 - x1 - x2)
    (hyddef : yd = L * (x1 - xd) - y1) :
    yd ^ 2 = xd ^ 3 + b := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have hL : L * (x1 - x2) = y1 + y2 := by
    rw [hLdef]
    exact div_mul_cancel₀ (y1 + y2) hd
  have hfx2 : (L * (x2 - x1) + y1) ^ 2 - (x2 ^ 3 + b) = 0 := by
    have hneg : L * (x2 - x1) + y1 = -y2 := by linear_combination -hL
    rw [hneg]
    linear_combination h2
  have hfx1 : y1 ^ 2 - (x1 ^ 3 + b) = 0 := by linear_combination h1
  have hinterp : (x1 - x2) * ((L * (xd - x1) + y1) ^ 2 - (xd ^ 3 + b)) =
      (xd - x2) * (y1 ^ 2 - (x1 ^ 3 + b)) -
        (xd - x1) * ((L * (x2 - x1) + y1) ^ 2 - (x2 ^ 3 + b)) := by
    rw [hxddef]
    ring
  rw [hfx1, hfx2] at hinterp
  have hzero : (x1 - x2) * ((L * (xd - x1) + y1) ^ 2 - (xd ^ 3 + b)) = 0 := by
    linear_combination hinterp
  have hfxd : (L * (xd - x1) + y1) ^ 2 - (xd ^ 3 + b) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hd
  have hyd_eq : yd = -(L * (xd - x1) + y1) := by
    rw [hyddef]
    ring
  rw [hyd_eq]
  linear_combination hfxd

/-- Affine completeness of RCB Algorithm 7 on `j = 0` curves with no rational 2-torsion. -/
theorem rcb_complete_affine_no_2torsion {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b : K)
    (hno2 : ∀ u : K, u ^ 3 + b ≠ 0)
    (x1 y1 x2 y2 : K)
    (haff1 : y1 ^ 2 = x1 ^ 3 + b) (haff2 : y2 ^ 2 = x2 ^ 3 + b) :
    rcbAdd b x1 y1 1 x2 y2 1 ≠ (0, 0, 0) := by
  have hy1_ne : y1 ≠ 0 := by
    intro hy1
    rw [hy1] at haff1
    exact hno2 x1 (by linear_combination -haff1)
  intro h0
  simp only [rcbAdd, Prod.mk.injEq] at h0
  rcases h0 with ⟨_, hY3, hZ3⟩
  by_cases hxeq : x1 = x2
  · have hy_sq : y2 ^ 2 = y1 ^ 2 := by rw [haff1, haff2, hxeq]
    have hy_cases : y2 = y1 ∨ y2 = -y1 := sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq
    rcases hy_cases with hyeq | hyneg
    · have hdb := rcb_double_affine b x1 y1 haff1
      rw [← hxeq, hyeq] at hZ3
      simp only [rcbAdd, Prod.mk.injEq] at hdb
      have h8 : (8 : K) * y1 ^ 3 = 0 := by
        rw [← hdb.2.2]
        exact hZ3
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have h8_ne : (8 : K) ≠ 0 := by
        have : (8 : K) = 2 * 4 := by norm_num
        rw [this]; exact mul_ne_zero h2 h4
      exact mul_ne_zero h8_ne (pow_ne_zero 3 hy1_ne) h8
    · rw [← hxeq, hyneg] at hY3
      have hsq := rcb_neg_4torsion_sq b x1 y1 haff1
      rw [hY3] at hsq
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have hden : 4 * y1 ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy1_ne)
      have hroot : ((x1 ^ 4 - 8 * b * x1) / (4 * y1 ^ 2)) ^ 3 + b = 0 := by
        rw [div_pow, div_add' _ _ _ (pow_ne_zero 3 hden), div_eq_zero_iff]
        left
        linear_combination hsq
      exact hno2 ((x1 ^ 4 - 8 * b * x1) / (4 * y1 ^ 2)) hroot
  · have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hxeq
    have hz_diff := rcb_z3_eq_neg_ny_diff b x1 y1 x2 y2 haff1 haff2
    rw [hZ3] at hz_diff
    set L := (y1 + y2) / (x1 - x2)
    set xd := L ^ 2 - x1 - x2
    set yd := L * (x1 - xd) - y1
    have hcurve := diff_point_on_curve b x1 y1 x2 y2 L xd yd haff1 haff2 hxeq rfl rfl rfl
    have hyd0 : yd = 0 := by
      have hmul : yd * (x1 - x2) ^ 3 =
          (y1 + y2) * (x1 * (x1 - x2) ^ 2 - ((y1 + y2) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) -
            y1 * (x1 - x2) ^ 3 := by
        simp only [yd, xd, L]
        field_simp [hd]
        ring
      have hprod : yd * (x1 - x2) ^ 3 = 0 := by
        rw [hmul]
        exact neg_eq_zero.mp hz_diff.symm
      exact (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 3 hd)
    have hroot : xd ^ 3 + b = 0 := by
      rw [hyd0] at hcurve
      linear_combination -hcurve
    exact hno2 xd hroot

/-- Full projective completeness of RCB Algorithm 7 on `j = 0` curves with no rational
    2-torsion points (`∀ u : K, u^3 + b ≠ 0`) over any field `K` with `char(K) ≠ 2`. -/
theorem rcb_complete_no_2torsion {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b : K)
    (hno2 : ∀ u : K, u ^ 3 + b ≠ 0)
    (X1 Y1 Z1 X2 Y2 Z2 : K)
    (hP1 : OnJ0Curve b X1 Y1 Z1) (hP2 : OnJ0Curve b X2 Y2 Z2) :
    rcbAdd b X1 Y1 Z1 X2 Y2 Z2 ≠ (0, 0, 0) := by
  rcases hP1 with ⟨heq1, hnz1⟩
  rcases hP2 with ⟨heq2, hnz2⟩
  have hY1_ne : Y1 ≠ 0 := by
    intro hY1
    by_cases hZ1 : Z1 = 0
    · rw [hY1, hZ1] at heq1
      have hX1 : X1 = 0 := by
        by_contra h
        exact pow_ne_zero 3 h (by linear_combination -heq1)
      rcases hnz1 with h | h | h
      · exact h hX1
      · exact h hY1
      · exact h hZ1
    · rw [hY1] at heq1
      have hroot : (X1 / Z1) ^ 3 + b = 0 := by
        rw [div_pow, div_add' _ _ _ (pow_ne_zero 3 hZ1), div_eq_zero_iff]
        left
        linear_combination -heq1
      exact hno2 (X1 / Z1) hroot
  have hY2_ne : Y2 ≠ 0 := by
    intro hY2
    by_cases hZ2 : Z2 = 0
    · rw [hY2, hZ2] at heq2
      have hX2 : X2 = 0 := by
        by_contra h
        exact pow_ne_zero 3 h (by linear_combination -heq2)
      rcases hnz2 with h | h | h
      · exact h hX2
      · exact h hY2
      · exact h hZ2
    · rw [hY2] at heq2
      have hroot : (X2 / Z2) ^ 3 + b = 0 := by
        rw [div_pow, div_add' _ _ _ (pow_ne_zero 3 hZ2), div_eq_zero_iff]
        left
        linear_combination -heq2
      exact hno2 (X2 / Z2) hroot
  by_cases hZ1 : Z1 = 0
  · have hX1 : X1 = 0 := by
      rw [hZ1] at heq1
      by_contra h
      exact pow_ne_zero 3 h (by linear_combination -heq1)
    rw [hX1, hZ1, rcb_zero_left]
    intro h0
    simp only [Prod.mk.injEq] at h0
    exact mul_ne_zero (pow_ne_zero 2 hY1_ne) (pow_ne_zero 2 hY2_ne) h0.2.1
  · by_cases hZ2 : Z2 = 0
    · have hX2 : X2 = 0 := by
        rw [hZ2] at heq2
        by_contra h
        exact pow_ne_zero 3 h (by linear_combination -heq2)
      rw [rcb_add_comm, hX2, hZ2, rcb_zero_left]
      intro h0
      simp only [Prod.mk.injEq] at h0
      exact mul_ne_zero (pow_ne_zero 2 hY2_ne) (pow_ne_zero 2 hY1_ne) h0.2.1
    · set x1 := X1 / Z1
      set y1 := Y1 / Z1
      set x2 := X2 / Z2
      set y2 := Y2 / Z2
      have hX1_eq : X1 = Z1 * x1 := by simp [x1, mul_div_cancel₀ _ hZ1]
      have hY1_eq : Y1 = Z1 * y1 := by simp [y1, mul_div_cancel₀ _ hZ1]
      have hZ1_eq : Z1 = Z1 * 1 := (mul_one Z1).symm
      have hX2_eq : X2 = Z2 * x2 := by simp [x2, mul_div_cancel₀ _ hZ2]
      have hY2_eq : Y2 = Z2 * y2 := by simp [y2, mul_div_cancel₀ _ hZ2]
      have hZ2_eq : Z2 = Z2 * 1 := (mul_one Z2).symm
      have haff1 : y1 ^ 2 = x1 ^ 3 + b := by
        simp only [x1, y1]
        field_simp [hZ1]
        linear_combination heq1
      have haff2 : y2 ^ 2 = x2 ^ 3 + b := by
        simp only [x2, y2]
        field_simp [hZ2]
        linear_combination heq2
      intro h0
      have hscale :
          rcbAdd b (Z1 * x1) (Z1 * y1) (Z1 * 1) (Z2 * x2) (Z2 * y2) (Z2 * 1) = (0, 0, 0) := by
        rwa [← hX1_eq, ← hY1_eq, ← hZ1_eq, ← hX2_eq, ← hY2_eq, ← hZ2_eq]
      rw [rcb_add_scale] at hscale
      simp only [Prod.mk.injEq] at hscale
      have hsc_ne : Z1 ^ 2 * Z2 ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2)
      have haff0 : rcbAdd b x1 y1 1 x2 y2 1 = (0, 0, 0) := by
        simp only [rcbAdd, Prod.mk.injEq]
        exact ⟨(mul_eq_zero.mp hscale.1).resolve_left hsc_ne,
               (mul_eq_zero.mp hscale.2.1).resolve_left hsc_ne,
               (mul_eq_zero.mp hscale.2.2).resolve_left hsc_ne⟩
      exact rcb_complete_affine_no_2torsion h2 b hno2 x1 y1 x2 y2 haff1 haff2 haff0

/-- Exact biconditional completeness theorem for Renes-Costello-Batina Algorithm 7 on
    j = 0 elliptic curves `E_b / K : Y^2 * Z = X^3 + b * Z^3` over any field `K` with `char(K) ≠ 2`:
    RCB Algorithm 7 is exception-free on all pairs `(P1, P2) ∈ E_b(K)^2` if and only if
    `x^3 + b = 0` has no root in `K` (equivalently `E_b(K)` has no rational 2-torsion point). -/
theorem rcb_complete_iff_no_2torsion {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b : K) :
    (∀ X1 Y1 Z1 X2 Y2 Z2 : K,
      OnJ0Curve b X1 Y1 Z1 → OnJ0Curve b X2 Y2 Z2 →
      rcbAdd b X1 Y1 Z1 X2 Y2 Z2 ≠ (0, 0, 0)) ↔
    (∀ u : K, u ^ 3 + b ≠ 0) := by
  constructor
  · intro hcomp u hu
    have hO : OnJ0Curve b 0 1 0 := ⟨by ring, Or.inr (Or.inl one_ne_zero)⟩
    have hT : OnJ0Curve b u 0 1 := ⟨by linear_combination -hu, Or.inr (Or.inr one_ne_zero)⟩
    exact hcomp 0 1 0 u 0 1 hO hT (rcb_zero_left_2torsion_vanishes b u)
  · intro hno2 X1 Y1 Z1 X2 Y2 Z2 hP1 hP2
    exact rcb_complete_no_2torsion h2 b hno2 X1 Y1 Z1 X2 Y2 Z2 hP1 hP2

/-- Packaged main theorem for T-7590 (J0-RCB-Complete.3). -/
theorem H3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b : K) :
    (∀ X1 Y1 Z1 X2 Y2 Z2 : K,
      OnJ0Curve b X1 Y1 Z1 → OnJ0Curve b X2 Y2 Z2 →
      rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2 ≠ (0, 0, 0)) ↔
    (∀ u : K, u ^ 3 + b ≠ 0) := by
  constructor
  · intro hcomp
    apply (rcb_complete_iff_no_2torsion h2 b).mp
    intro X1 Y1 Z1 X2 Y2 Z2 hP1 hP2
    rw [← rcb_alg7_eq]
    exact hcomp X1 Y1 Z1 X2 Y2 Z2 hP1 hP2
  · intro hno2 X1 Y1 Z1 X2 Y2 Z2 hP1 hP2
    rw [rcb_alg7_eq]
    exact rcb_complete_no_2torsion h2 b hno2 X1 Y1 Z1 X2 Y2 Z2 hP1 hP2

end ECDLP.R366J0
