import Mathlib.Tactic

namespace ECDLP.R969J0

/-- Closed-form x^3-rational doubling x-coordinate on E_b : y^2 = x^3 + b (j = 0). -/
def dblX {F : Type*} [Field F] (b x : F) : F :=
  x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))

/-- Closed-form x^3-rational doubling y-coordinate on E_b : y^2 = x^3 + b (j = 0). -/
def dblY {F : Type*} [Field F] (b x y : F) : F :=
  (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y * (x ^ 3 + b))

/-- Iterated m-fold rational doubling on E_b : y^2 = x^3 + b. -/
def iterDbl {F : Type*} [Field F] (b : F) : ℕ → F × F → F × F
  | 0, p => p
  | m + 1, p =>
      let q := iterDbl b m p
      (dblX b q.1, dblY b q.1 q.2)

/-- Over any commutative ring, ω^2 + ω + 1 = 0 implies ω^3 = 1. -/
theorem omega_cube_eq_one {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Over any commutative ring, ω^2 satisfies the third cyclotomic equation. -/
theorem omega_sq_cyclotomic {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
  linear_combination (ω ^ 2 - ω + 1) * hω

/-- Scaling x by any power ω^k leaves x^3 strictly invariant over any CommRing R. -/
theorem omega_pow_mul_cube {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x : R) (k : ℕ) :
    (ω ^ k * x) ^ 3 = x ^ 3 := by
  have h3 : ω ^ 3 = 1 := omega_cube_eq_one hω
  calc
    (ω ^ k * x) ^ 3 = (ω ^ 3) ^ k * x ^ 3 := by ring
    _ = 1 ^ k * x ^ 3 := by rw [h3]
    _ = x ^ 3 := by simp

/-- Scaling x by ω leaves x^3 invariant. -/
theorem omega_mul_cube {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x : R) :
    (ω * x) ^ 3 = x ^ 3 := by
  simpa using omega_pow_mul_cube hω x 1

/-- Scaling x by ω leaves x^6 invariant. -/
theorem omega_mul_sixth {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x : R) :
    (ω * x) ^ 6 = x ^ 6 := by
  calc
    (ω * x) ^ 6 = ((ω * x) ^ 3) ^ 2 := by ring
    _ = (x ^ 3) ^ 2 := by rw [omega_mul_cube hω x]
    _ = x ^ 6 := by ring

/-- Component theorem: x-coordinate φ-equivariance of j = 0 point doubling. -/
theorem dblX_phi_equivariant {F : Type*} [Field F] (b ω x : F)
    (hω : ω ^ 2 + ω + 1 = 0) :
    dblX b (ω * x) = ω * dblX b x := by
  unfold dblX
  rw [omega_mul_cube hω x]
  ring

/-- Component theorem: y-coordinate φ-equivariance of j = 0 point doubling. -/
theorem dblY_phi_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) :
    dblY b (ω * x) y = dblY b x y := by
  unfold dblY
  rw [omega_mul_cube hω x, omega_mul_sixth hω x]

/-- Reduction contract ECDLP.R969J0.H3: for any field F and b, ω, x, y ∈ F with
ω^2 + ω + 1 = 0, point doubling on E_b : y^2 = x^3 + b is strictly φ-equivariant:
dblX(b, ωx) = ω · dblX(b, x) and dblY(b, ωx, y) = dblY(b, x, y). -/
theorem H3 {F : Type*} [Field F] (b ω x y : F) (hω : ω ^ 2 + ω + 1 = 0) :
    dblX b (ω * x) = ω * dblX b x ∧ dblY b (ω * x) y = dblY b x y :=
  ⟨dblX_phi_equivariant b ω x hω, dblY_phi_equivariant b ω x y hω⟩

/-- φ²-equivariance of j = 0 point doubling. -/
theorem dbl_phi_sq_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) :
    dblX b (ω ^ 2 * x) = ω ^ 2 * dblX b x ∧ dblY b (ω ^ 2 * x) y = dblY b x y :=
  H3 b (ω ^ 2) x y (omega_sq_cyclotomic hω)

/-- Full inductive φ^k-equivariance for every natural number k : ℕ. -/
theorem dbl_phi_pow_equivariant {F : Type*} [Field F] (b ω x y : F)
    (hω : ω ^ 2 + ω + 1 = 0) (k : ℕ) :
    dblX b (ω ^ k * x) = ω ^ k * dblX b x ∧ dblY b (ω ^ k * x) y = dblY b x y := by
  unfold dblX dblY
  have h3 : (ω ^ k * x) ^ 3 = x ^ 3 := omega_pow_mul_cube hω x k
  have h6 : (ω ^ k * x) ^ 6 = x ^ 6 := by
    calc
      (ω ^ k * x) ^ 6 = ((ω ^ k * x) ^ 3) ^ 2 := by ring
      _ = (x ^ 3) ^ 2 := by rw [h3]
      _ = x ^ 6 := by ring
  rw [h3, h6]
  constructor
  · ring
  · rfl

/-- Negation equivariance of j = 0 point doubling: [2](-P) = -[2]P. -/
theorem dbl_neg_equivariant {F : Type*} [Field F] (b x y : F) :
    dblX b x = dblX b x ∧ dblY b x (-y) = -dblY b x y := by
  unfold dblY
  constructor
  · rfl
  · rw [show 8 * -y * (x ^ 3 + b) = -(8 * y * (x ^ 3 + b)) by ring, div_neg]

/-- Full 6-element CM automorphism group G_6 = ⟨φ, [-1]⟩ equivariance:
for every k : ℕ and sign s ∈ {1, -1},
dbl(ω^k · x, s · y) = (ω^k · dblX(b, x), s · dblY(b, x, y)). -/
theorem dbl_g6_equivariant {F : Type*} [Field F] (b ω x y s : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    dblX b (ω ^ k * x) = ω ^ k * dblX b x ∧
    dblY b (ω ^ k * x) (s * y) = s * dblY b x y := by
  have hpow := dbl_phi_pow_equivariant b ω x (s * y) hω k
  constructor
  · exact hpow.1
  · rw [hpow.2]
    rcases hs with rfl | rfl
    · simp
    · simp only [neg_one_mul]
      exact (dbl_neg_equivariant b x y).2

/-- Iterated m-fold doubling φ-equivariance: [2^m](φ(P)) = φ([2^m]P) on explicit
rational coordinates for every doubling depth m : ℕ. -/
theorem iterDbl_phi_equivariant {F : Type*} [Field F] (b ω : F)
    (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) (x y : F) :
    iterDbl b m (ω * x, y) = (ω * (iterDbl b m (x, y)).1, (iterDbl b m (x, y)).2) := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    simp only [iterDbl]
    rw [ih]
    have hstep := H3 b ω (iterDbl b m (x, y)).1 (iterDbl b m (x, y)).2 hω
    exact Prod.ext hstep.1 hstep.2

/-- Quotient-coordinate u = x^3 invariance: dblX(b, ωx)^3 = dblX(b, x)^3, proving doubling
descends to a well-defined rational map on the G_6-quotient coordinate u = x^3. -/
theorem dblX_cube_invariant {F : Type*} [Field F] (b ω x : F)
    (hω : ω ^ 2 + ω + 1 = 0) :
    dblX b (ω * x) ^ 3 = dblX b x ^ 3 := by
  rw [dblX_phi_equivariant b ω x hω, omega_mul_cube hω (dblX b x)]

/-- Explicit G_6-quotient descent formula in u = x^3:
dblX(b, x)^3 = u (u - 8b)^3 / (64 (u + b)^3). -/
theorem dblX_cube_quotient_formula {F : Type*} [Field F] (b x : F) :
    dblX b x ^ 3 = x ^ 3 * (x ^ 3 - 8 * b) ^ 3 / (64 * (x ^ 3 + b) ^ 3) := by
  unfold dblX
  rw [div_pow]
  ring

/-- Geometric tangent-slope transformation under φ: if lam*(2*y) = 3*x^2 at P = (x, y),
then (ω^2 * lam)*(2*y) = 3*(ω*x)^2 at φ(P) = (ω*x, y) over any CommRing R. -/
theorem tangent_slope_phi_equivariant {R : Type*} [CommRing R] {ω x y lam : R}
    (hlam : lam * (2 * y) = 3 * x ^ 2) :
    (ω ^ 2 * lam) * (2 * y) = 3 * (ω * x) ^ 2 := by
  linear_combination ω ^ 2 * hlam

end ECDLP.R969J0
