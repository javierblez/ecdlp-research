import Mathlib.Tactic

namespace ECDLP.R366J0

/-- Straight-line 33-step Renes-Costello-Batina (RCB) Algorithm 7 for complete
    projective point addition on j = 0 short Weierstrass curves
    Y^2 * Z = X^3 + b * Z^3 (12 general multiplications + 2 multiplications by 3*b,
    zero conditional branches). -/
def rcbAlg7 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let b3 := 3 * b
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let y3_0 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t0_1 := (t0 + t0) + t0
  let t2_1 := b3 * t2
  let z3_0 := t1 + t2_1
  let t1_1 := t1 - t2_1
  let y3_1 := b3 * y3_0
  let x3 := t3 * t1_1 - t4 * y3_1
  let y3 := t1_1 * z3_0 + y3_1 * t0_1
  let z3 := z3_0 * t4 + t0_1 * t3
  (x3, y3, z3)

/-- Closed-form RCB X3 polynomial for j = 0 curves. -/
def rcbX3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (X1 * Y2 + X2 * Y1) * (Y1 * Y2 - 3 * b * Z1 * Z2) -
    3 * b * (Y1 * Z2 + Y2 * Z1) * (X1 * Z2 + X2 * Z1)

/-- Closed-form RCB Y3 polynomial for j = 0 curves. -/
def rcbY3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Y2 - 3 * b * Z1 * Z2) +
    9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1)

/-- Closed-form RCB Z3 polynomial for j = 0 curves. -/
def rcbZ3 {R : Type*} [CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R :=
  (Y1 * Y2 + 3 * b * Z1 * Z2) * (Y1 * Z2 + Y2 * Z1) +
    3 * X1 * X2 * (X1 * Y2 + X2 * Y1)

/-- Exact equivalence between the straight-line 12M + 2m_{3b} RCB Algorithm 7
    register schedule and the closed-form RCB projective polynomials. -/
theorem rcbAlg7_eq_closed_form {R : Type*} [CommRing R]
    (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2 =
      (rcbX3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbY3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbZ3 b X1 Y1 Z1 X2 Y2 Z2) := by
  dsimp only [rcbAlg7, rcbX3, rcbY3, rcbZ3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact coordinatewise commutativity of RCB Algorithm 7. -/
theorem rcbAlg7_comm {R : Type*} [CommRing R]
    (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2 = rcbAlg7 b X2 Y2 Z2 X1 Y1 Z1 := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact projective homogeneity of degree 2 in the first argument. -/
theorem rcbAlg7_scale_left {R : Type*} [CommRing R]
    (b s X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAlg7 b (s * X1) (s * Y1) (s * Z1) X2 Y2 Z2 =
      let p := rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2
      (s ^ 2 * p.1, s ^ 2 * p.2.1, s ^ 2 * p.2.2) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact projective homogeneity of degree 2 in the second argument. -/
theorem rcbAlg7_scale_right {R : Type*} [CommRing R]
    (b t X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAlg7 b X1 Y1 Z1 (t * X2) (t * Y2) (t * Z2) =
      let p := rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2
      (t ^ 2 * p.1, t ^ 2 * p.2.1, t ^ 2 * p.2.2) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact addition of two projective representatives of the point at infinity. -/
theorem rcbAlg7_zero_zero {R : Type*} [CommRing R] (b c1 c2 : R) :
    rcbAlg7 b 0 c1 0 0 c2 0 = (0, (c1 * c2) ^ 2, 0) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact left identity law for any projective representative (0 : c : 0) of infinity. -/
theorem rcbAlg7_zero_left {R : Type*} [CommRing R] (b c X2 Y2 Z2 : R) :
    rcbAlg7 b 0 c 0 X2 Y2 Z2 = (c ^ 2 * Y2 * X2, c ^ 2 * Y2 * Y2, c ^ 2 * Y2 * Z2) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact right identity law for any projective representative (0 : c : 0) of infinity. -/
theorem rcbAlg7_zero_right {R : Type*} [CommRing R] (b X1 Y1 Z1 c : R) :
    rcbAlg7 b X1 Y1 Z1 0 c 0 = (c ^ 2 * Y1 * X1, c ^ 2 * Y1 * Y1, c ^ 2 * Y1 * Z1) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Exact inverse law: P + (-P) has X3 = 0 and Z3 = 0 identically. -/
theorem rcbAlg7_neg {R : Type*} [CommRing R] (b X Y Z : R) :
    rcbAlg7 b X Y Z X (-Y) Z = (0, Y ^ 4 - 9 * b ^ 2 * Z ^ 4 + 18 * b * X ^ 3 * Z, 0) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- On the curve Y^2 * Z = X^3 + b * Z^3, the Y-coordinate of P + (-P) satisfies
    Y3 * Z^2 = X^6 + 20 * b * X^3 * Z^3 - 8 * b^2 * Z^6 (homogenized 4-division polynomial f4). -/
theorem rcbAlg7_neg_on_curve {R : Type*} [CommRing R]
    (b X Y Z : R) (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    (rcbAlg7 b X Y Z X (-Y) Z).2.1 * Z ^ 2 =
      X ^ 6 + 20 * b * X ^ 3 * Z ^ 3 - 8 * b ^ 2 * Z ^ 6 := by
  rw [rcbAlg7_neg]
  dsimp only
  linear_combination (Y ^ 2 * Z + X ^ 3 + b * Z ^ 3) * hE

/-- Exact doubling specialization of RCB Algorithm 7 on Y^2 * Z = X^3 + b * Z^3. -/
theorem rcbAlg7_double_on_curve {R : Type*} [CommRing R]
    (b X Y Z : R) (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    rcbAlg7 b X Y Z X Y Z =
      (2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2),
       Y ^ 4 + 18 * b * Y ^ 2 * Z ^ 2 - 27 * b ^ 2 * Z ^ 4,
       8 * Y ^ 3 * Z) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · linear_combination -18 * b * Z * hE
  · linear_combination -6 * Y * hE

/-- On Y^2 * Z = X^3 + b * Z^3, the RCB Algorithm 7 doubling output (X3, Y3, Z3)
    satisfies Y3^2 * Z3 = X3^3 + b * Z3^3 identically. -/
theorem rcbAlg7_double_preserves_curve {R : Type*} [CommRing R]
    (b X Y Z : R) (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) :
    let p := rcbAlg7 b X Y Z X Y Z
    p.2.1 ^ 2 * p.2.2 = p.1 ^ 3 + b * p.2.2 ^ 3 := by
  rw [rcbAlg7_double_on_curve b X Y Z hE]
  dsimp only
  linear_combination 8 * Y ^ 3 * (Y ^ 2 - 9 * b * Z ^ 2) ^ 3 * hE

/-- Exact coordinatewise CM omega-equivariance of RCB Algorithm 7 whenever omega^3 = 1. -/
theorem rcbAlg7_cm_equivariant {R : Type*} [CommRing R]
    (b ω X1 Y1 Z1 X2 Y2 Z2 : R) (hω : ω ^ 3 = 1) :
    rcbAlg7 b (ω * X1) Y1 Z1 (ω * X2) Y2 Z2 =
      let p := rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2
      (ω * p.1, p.2.1, p.2.2) := by
  dsimp only [rcbAlg7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · linear_combination 9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1) * hω
  · linear_combination 3 * X1 * X2 * (X1 * Y2 + X2 * Y1) * hω

/-- Modular CM omega-equivariance over Z whenever p | (omega^3 - 1). -/
theorem rcbAlg7_cm_equivariance_mod (p b ω X1 Y1 Z1 X2 Y2 Z2 : ℤ)
    (hp : p ∣ (ω ^ 3 - 1)) :
    let lhs := rcbAlg7 b (ω * X1) Y1 Z1 (ω * X2) Y2 Z2
    let rhs := rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2
    p ∣ (lhs.1 - ω * rhs.1) ∧ p ∣ (lhs.2.1 - rhs.2.1) ∧ p ∣ (lhs.2.2 - rhs.2.2) := by
  rcases hp with ⟨q, hq⟩
  dsimp only [rcbAlg7]
  refine ⟨⟨0, by ring⟩,
          ⟨9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1) * q, by linear_combination 9 * b * X1 * X2 * (X1 * Z2 + X2 * Z1) * hq⟩,
          ⟨3 * X1 * X2 * (X1 * Y2 + X2 * Y1) * q, by linear_combination 3 * X1 * X2 * (X1 * Y2 + X2 * Y1) * hq⟩⟩

/-- Non-cube criterion for absence of rational 2-torsion: if x^3 + b != 0 for all x in K,
    then every affine point (Z != 0) on Y^2 * Z = X^3 + b * Z^3 has Y != 0. -/
theorem no_two_torsion_of_noncube {K : Type*} [Field K]
    (b X Y Z : K) (hnc : ∀ x : K, x ^ 3 + b ≠ 0)
    (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) (hZ : Z ≠ 0) : Y ≠ 0 := by
  intro hY
  have h0 : X ^ 3 + b * Z ^ 3 = 0 := by
    rw [hY] at hE
    simpa using hE.symm
  apply hnc (X / Z)
  have hZ3 : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
  field_simp [hZ3]
  linear_combination h0

/-- Over a field of characteristic != 2 with -b a non-cube, RCB Algorithm 7 never
    produces (0, 0, 0) on O+O, O+P, P+O, or P+P for any affine curve point P. -/
theorem rcbAlg7_no_zero_output_edge_cases {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b X Y Z : K)
    (hnc : ∀ x : K, x ^ 3 + b ≠ 0)
    (hE : Y ^ 2 * Z = X ^ 3 + b * Z ^ 3) (hZ : Z ≠ 0) :
    (rcbAlg7 b 0 1 0 0 1 0).2.1 ≠ 0 ∧
    (rcbAlg7 b 0 1 0 X Y Z).2.2 ≠ 0 ∧
    (rcbAlg7 b X Y Z 0 1 0).2.2 ≠ 0 ∧
    (rcbAlg7 b X Y Z X Y Z).2.2 ≠ 0 := by
  have hY : Y ≠ 0 := no_two_torsion_of_noncube b X Y Z hnc hE hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rcbAlg7_zero_zero]
    simp
  · rw [rcbAlg7_zero_left]
    simp [hY, hZ]
  · rw [rcbAlg7_zero_right]
    simp [hY, hZ]
  · rw [rcbAlg7_double_on_curve b X Y Z hE]
    have h8 : (8 : K) ≠ 0 := by
      have h8eq : (8 : K) = (2 : K) ^ 3 := by norm_num
      rw [h8eq]
      exact pow_ne_zero 3 h2
    exact mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 3 hY)) hZ

/-- Packaged Theorem H2 for subtask J0-RCB-Complete.2 (T-7589 / R897):
    exact correctness of straight-line 12M + 2m_{3b} RCB Algorithm 7,
    commutativity, identity, inverse, doubling curve-preservation, and CM equivariance. -/
theorem H2 {R : Type*} [CommRing R] (b ω X1 Y1 Z1 X2 Y2 Z2 : R)
    (hE1 : Y1 ^ 2 * Z1 = X1 ^ 3 + b * Z1 ^ 3) (hω : ω ^ 3 = 1) :
    rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2 =
      (rcbX3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbY3 b X1 Y1 Z1 X2 Y2 Z2,
       rcbZ3 b X1 Y1 Z1 X2 Y2 Z2) ∧
    rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2 = rcbAlg7 b X2 Y2 Z2 X1 Y1 Z1 ∧
    rcbAlg7 b 0 1 0 X1 Y1 Z1 = (Y1 * X1, Y1 * Y1, Y1 * Z1) ∧
    (rcbAlg7 b X1 Y1 Z1 X1 (-Y1) Z1).1 = 0 ∧
    (rcbAlg7 b X1 Y1 Z1 X1 (-Y1) Z1).2.2 = 0 ∧
    (let p := rcbAlg7 b X1 Y1 Z1 X1 Y1 Z1; p.2.1 ^ 2 * p.2.2 = p.1 ^ 3 + b * p.2.2 ^ 3) ∧
    rcbAlg7 b (ω * X1) Y1 Z1 (ω * X2) Y2 Z2 =
      (ω * (rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2).1,
       (rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2).2.1,
       (rcbAlg7 b X1 Y1 Z1 X2 Y2 Z2).2.2) := by
  refine ⟨rcbAlg7_eq_closed_form b X1 Y1 Z1 X2 Y2 Z2,
          rcbAlg7_comm b X1 Y1 Z1 X2 Y2 Z2,
          by simpa using rcbAlg7_zero_left b 1 X1 Y1 Z1,
          by rw [rcbAlg7_neg],
          by rw [rcbAlg7_neg],
          rcbAlg7_double_preserves_curve b X1 Y1 Z1 hE1,
          rcbAlg7_cm_equivariant b ω X1 Y1 Z1 X2 Y2 Z2 hω⟩

end ECDLP.R366J0
