import Mathlib.Tactic

namespace ECDLP.J1728

/-- Affine curve predicate for the j = 1728 elliptic curve E_a : y^2 = x^3 + a * x. -/
def OnJ1728 {R : Type*} [CommRing R] (a x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x

/-- Order-4 Gaussian-integer CM endomorphism iota(x, y) = (-x, i * y). -/
def iota {R : Type*} [CommRing R] (i : R) (P : R × R) : R × R :=
  (-P.1, i * P.2)

/-- Affine negation on E_a : -(x, y) = (x, -y). -/
def negPt {R : Type*} [CommRing R] (P : R × R) : R × R :=
  (P.1, -P.2)

/-- Affine tangent-line doubling slope lambda = (3 * x^2 + a) / (2 * y) on E_a. -/
def dblSlope {K : Type*} [Field K] (a x y : K) : K :=
  (3 * x ^ 2 + a) / (2 * y)

/-- Affine tangent-line doubling x-coordinate dblX(a, x, y) = lambda^2 - 2 * x. -/
def dblX {K : Type*} [Field K] (a x y : K) : K :=
  (dblSlope a x y) ^ 2 - 2 * x

/-- Affine tangent-line doubling y-coordinate dblY(a, x, y) = lambda * (x - dblX) - y. -/
def dblY {K : Type*} [Field K] (a x y : K) : K :=
  dblSlope a x y * (x - dblX a x y) - y

/-- Affine tangent-line doubling map on pairs. -/
def dblPt {K : Type*} [Field K] (a : K) (P : K × K) : K × K :=
  (dblX a P.1 P.2, dblY a P.1 P.2)

/-- Affine chord-addition slope, x-coordinate, and y-coordinate for P1 != +-P2. -/
def chordSlope {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (y2 - y1) / (x2 - x1)

def addX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (chordSlope x1 y1 x2 y2) ^ 2 - x1 - x2

def addY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  chordSlope x1 y1 x2 y2 * (x1 - addX x1 y1 x2 y2) - y1

/-- Gaussian-integer norm N(u, v) = u^2 + v^2 in Z[i]. -/
def gaussNorm {R : Type*} [CommRing R] (u v : R) : R :=
  u ^ 2 + v ^ 2

/-! ### Part 1: Basic Z[i] algebra, curve soundness, and order-4 negation -/

theorem i_pow_four {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1) :
    i ^ 4 = 1 := by
  calc
    i ^ 4 = (i ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hi]
    _ = 1 := by ring

theorem i_ne_zero {K : Type*} [Field K] {i : K} (hi : i ^ 2 = -1) : i ≠ 0 := by
  intro h0
  rw [h0] at hi
  norm_num at hi

theorem i_ne_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) :
    i ≠ 1 := by
  intro h1
  rw [h1] at hi
  apply h2
  linear_combination hi

theorem i_ne_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) :
    i ≠ -1 := by
  intro h1
  rw [h1] at hi
  apply h2
  linear_combination hi

theorem i_inv_eq_neg {K : Type*} [Field K] {i : K} (hi : i ^ 2 = -1) :
    i⁻¹ = -i := by
  have hi0 : i ≠ 0 := i_ne_zero hi
  apply mul_left_cancel₀ hi0
  rw [mul_inv_cancel₀ hi0]
  linear_combination hi

/-- Theorem 1a (Curve soundness under iota, unconditional over any CommRing):
if OnJ1728 a x y and i^2 = -1, then OnJ1728 a (-x) (i * y). -/
theorem iota_sound {R : Type*} [CommRing R] {i a x y : R}
    (hi : i ^ 2 = -1) (hcurve : OnJ1728 a x y) :
    OnJ1728 a (-x) (i * y) := by
  unfold OnJ1728 at hcurve ⊢
  calc
    (i * y) ^ 2 = i ^ 2 * y ^ 2 := by ring
    _ = (-1) * (x ^ 3 + a * x) := by rw [hi, hcurve]
    _ = (-x) ^ 3 + a * (-x) := by ring

/-- Theorem 1b (Order-4 negation law iota^2 = [-1]):
iota(iota(x, y)) = (x, -y). -/
theorem iota_sq_eq_neg {R : Type*} [CommRing R] {i : R}
    (hi : i ^ 2 = -1) (x y : R) :
    iota i (iota i (x, y)) = (x, -y) := by
  unfold iota
  dsimp only
  ext
  · ring
  · calc
      i * (i * y) = i ^ 2 * y := by ring
      _ = (-1) * y := by rw [hi]
      _ = -y := by ring

/-- Theorem 1c (Order-4 periodicity iota^4 = id):
applying iota four times returns the original point. -/
theorem iota_iter_four {R : Type*} [CommRing R] {i : R}
    (hi : i ^ 2 = -1) (P : R × R) :
    (iota i)^[4] P = P := by
  rcases P with ⟨x, y⟩
  change iota i (iota i (iota i (iota i (x, y)))) = (x, y)
  rw [iota_sq_eq_neg hi x y, iota_sq_eq_neg hi x (-y)]
  ext <;> ring

/-- Unique affine fixed point of iota on E_a (char != 2) is the 2-torsion point (0, 0). -/
theorem iota_fixed_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1)
    (P : K × K) :
    iota i P = P ↔ P = (0, 0) := by
  rcases P with ⟨x, y⟩
  unfold iota
  dsimp only
  constructor
  · intro h
    have hx : -x = x := congrArg Prod.fst h
    have hy : i * y = y := congrArg Prod.snd h
    have h2x : (2 : K) * x = 0 := by linear_combination -hx
    have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left h2
    have hiy : (i - 1) * y = 0 := by linear_combination hy
    have hi1 : i - 1 ≠ 0 := sub_ne_zero.mpr (i_ne_one h2 hi)
    have hy0 : y = 0 := (mul_eq_zero.mp hiy).resolve_left hi1
    ext <;> assumption
  · intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    ext <;> ring

/-- Exact 4-element orbit distinctness for x != 0 and y != 0 (char != 2). -/
theorem iota_orbit_pairwise_ne {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i x y : K}
    (hi : i ^ 2 = -1) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x, y) ≠ (-x, i * y) ∧
    (x, y) ≠ (x, -y) ∧
    (x, y) ≠ (-x, -i * y) ∧
    (-x, i * y) ≠ (x, -y) ∧
    (-x, i * y) ≠ (-x, -i * y) ∧
    (x, -y) ≠ (-x, -i * y) := by
  have hx_neg : x ≠ -x := by
    intro h
    have : (2 : K) * x = 0 := by linear_combination h
    exact hx ((mul_eq_zero.mp this).resolve_left h2)
  have hy_neg : y ≠ -y := by
    intro h
    have : (2 : K) * y = 0 := by linear_combination h
    exact hy ((mul_eq_zero.mp this).resolve_left h2)
  have hiy_neg : i * y ≠ -i * y := by
    intro h
    have hmul : (2 : K) * i * y = 0 := by linear_combination h
    have h2i : (2 : K) * i ≠ 0 := mul_ne_zero h2 (i_ne_zero hi)
    exact hy ((mul_eq_zero.mp hmul).resolve_left h2i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hx_neg (congrArg Prod.fst h)
  · intro h; exact hy_neg (congrArg Prod.snd h)
  · intro h; exact hx_neg (congrArg Prod.fst h)
  · intro h; exact hx_neg (congrArg Prod.fst h).symm
  · intro h; exact hiy_neg (congrArg Prod.snd h)
  · intro h; exact hx_neg (congrArg Prod.fst h)

/-! ### Part 2: Affine tangent-line doubling curve soundness & rational collapse -/

/-- Cleared-denominator CommRing curve-soundness identity for tangent doubling on E_a. -/
theorem dbl_sound_commRing {R : Type*} [CommRing R] {a x y lam : R}
    (hcurve : y ^ 2 = x ^ 3 + a * x) (hlam : lam * (2 * y) = 3 * x ^ 2 + a) :
    (lam * (x - (lam ^ 2 - 2 * x)) - y) ^ 2 =
      (lam ^ 2 - 2 * x) ^ 3 + a * (lam ^ 2 - 2 * x) := by
  linear_combination hcurve + (lam ^ 2 - 3 * x) * hlam

/-- Theorem 2 (Doubling curve soundness on E_a):
if OnJ1728 a x y, 2 != 0, and y != 0, then OnJ1728 a (dblX a x y) (dblY a x y). -/
theorem dbl_sound {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a x y : K}
    (hcurve : OnJ1728 a x y) (hy : y ≠ 0) :
    OnJ1728 a (dblX a x y) (dblY a x y) := by
  unfold OnJ1728 at hcurve ⊢
  unfold dblX dblY
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero h2 hy
  have hlam : dblSlope a x y * (2 * y) = 3 * x ^ 2 + a := by
    unfold dblSlope
    exact div_mul_cancel₀ (3 * x ^ 2 + a) h2y
  exact dbl_sound_commRing hcurve hlam

/-- Exact rational collapse of dblX on E_a : dblX(a, x, y) = (x^2 - a)^2 / (4 * y^2). -/
theorem dblX_rational_collapse {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a x y : K}
    (hcurve : OnJ1728 a x y) (hy : y ≠ 0) :
    dblX a x y = (x ^ 2 - a) ^ 2 / (4 * y ^ 2) := by
  unfold OnJ1728 at hcurve
  unfold dblX dblSlope
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero h2 hy
  have h4y2 : (4 : K) * y ^ 2 ≠ 0 := by
    have : (4 : K) * y ^ 2 = (2 * y) ^ 2 := by ring
    rw [this]
    exact pow_ne_zero 2 h2y
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  field_simp [h2y, h4y2, h4]
  rw [hcurve]
  ring

/-! ### Part 3: Strict iota-equivariance of doubling & chord addition -/

/-- Tangent slope transforms by -i under iota: dblSlope(a, -x, i*y) = -i * dblSlope(a, x, y). -/
theorem dblSlope_iota_equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i a x y : K}
    (hi : i ^ 2 = -1) (hy : y ≠ 0) :
    dblSlope a (-x) (i * y) = -i * dblSlope a x y := by
  unfold dblSlope
  have hi0 : i ≠ 0 := i_ne_zero hi
  have h2y : (2 : K) * y ≠ 0 := mul_ne_zero h2 hy
  have h2iy : (2 : K) * (i * y) ≠ 0 := mul_ne_zero h2 (mul_ne_zero hi0 hy)
  field_simp [h2y, h2iy]
  linear_combination (3 * x ^ 2 + a) * hi

/-- Theorem 3a (Strict iota-equivariance of dblX):
dblX(a, -x, i * y) = -dblX(a, x, y) for 2 != 0, y != 0, i^2 = -1. -/
theorem dblX_iota_equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i a x y : K}
    (hi : i ^ 2 = -1) (hy : y ≠ 0) :
    dblX a (-x) (i * y) = -dblX a x y := by
  unfold dblX
  rw [dblSlope_iota_equiv h2 hi hy]
  calc
    (-i * dblSlope a x y) ^ 2 - 2 * -x = i ^ 2 * (dblSlope a x y) ^ 2 + 2 * x := by ring
    _ = (-1) * (dblSlope a x y) ^ 2 + 2 * x := by rw [hi]
    _ = -((dblSlope a x y) ^ 2 - 2 * x) := by ring

/-- Theorem 3b (Strict iota-equivariance of dblY):
dblY(a, -x, i * y) = i * dblY(a, x, y) for 2 != 0, y != 0, i^2 = -1. -/
theorem dblY_iota_equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i a x y : K}
    (hi : i ^ 2 = -1) (hy : y ≠ 0) :
    dblY a (-x) (i * y) = i * dblY a x y := by
  unfold dblY
  rw [dblSlope_iota_equiv h2 hi hy, dblX_iota_equiv h2 hi hy]
  ring

/-- Theorem 3c (Unified pair-level strict iota-equivariance):
[2](iota(P)) = iota([2](P)). -/
theorem dblPt_iota_equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {i a : K}
    (hi : i ^ 2 = -1) {P : K × K} (hy : P.2 ≠ 0) :
    dblPt a (iota i P) = iota i (dblPt a P) := by
  rcases P with ⟨x, y⟩
  unfold dblPt iota
  dsimp only at hy ⊢
  ext
  · exact dblX_iota_equiv h2 hi hy
  · exact dblY_iota_equiv h2 hi hy

/-- Negation equivariance of affine doubling on E_a. -/
theorem dbl_neg_equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a x y : K} (hy : y ≠ 0) :
    dblX a x (-y) = dblX a x y ∧ dblY a x (-y) = -dblY a x y := by
  have hslope : dblSlope a x (-y) = -dblSlope a x y := by
    unfold dblSlope
    have h2y : (2 : K) * y ≠ 0 := mul_ne_zero h2 hy
    have h2ny : (2 : K) * (-y) ≠ 0 := mul_ne_zero h2 (neg_ne_zero.mpr hy)
    field_simp [h2y, h2ny]
  have hx : dblX a x (-y) = dblX a x y := by
    unfold dblX
    rw [hslope]
    ring
  refine ⟨hx, ?_⟩
  unfold dblY
  rw [hslope, hx]
  ring

/-- Strict iota-equivariance of affine chord addition on E_a (for x1 != x2). -/
theorem add_iota_equiv {K : Type*} [Field K] {i x1 y1 x2 y2 : K}
    (hi : i ^ 2 = -1) (hne : x1 ≠ x2) :
    addX (-x1) (i * y1) (-x2) (i * y2) = -addX x1 y1 x2 y2 ∧
    addY (-x1) (i * y1) (-x2) (i * y2) = i * addY x1 y1 x2 y2 := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hndx : -x2 - -x1 ≠ 0 := by
    intro h
    apply hdx
    linear_combination -h
  have hslope : chordSlope (-x1) (i * y1) (-x2) (i * y2) = -i * chordSlope x1 y1 x2 y2 := by
    unfold chordSlope
    field_simp [hdx, hndx]
    ring
  have hx : addX (-x1) (i * y1) (-x2) (i * y2) = -addX x1 y1 x2 y2 := by
    unfold addX
    rw [hslope]
    calc
      (-i * chordSlope x1 y1 x2 y2) ^ 2 - -x1 - -x2 =
          i ^ 2 * (chordSlope x1 y1 x2 y2) ^ 2 + x1 + x2 := by ring
      _ = (-1) * (chordSlope x1 y1 x2 y2) ^ 2 + x1 + x2 := by rw [hi]
      _ = -((chordSlope x1 y1 x2 y2) ^ 2 - x1 - x2) := by ring
  refine ⟨hx, ?_⟩
  unfold addY
  rw [hslope, hx]
  ring

/-! ### Part 4: Gaussian-integer Z[i] norm & 4-fold GLV kernel divisibility -/

/-- Multiplicativity of the Gaussian-integer norm N(u, v) = u^2 + v^2. -/
theorem gaussNorm_mul {R : Type*} [CommRing R] (u1 v1 u2 v2 : R) :
    gaussNorm (u1 * u2 - v1 * v2) (u1 * v2 + v1 * u2) =
      gaussNorm u1 v1 * gaussNorm u2 v2 := by
  unfold gaussNorm
  ring

/-- Every vector (u, v) in the j = 1728 GLV kernel lattice (u + v*lam = 0 mod r with lam^2 + 1 = 0 mod r)
has r dividing its Gaussian norm u^2 + v^2. -/
theorem glv_kernel_gaussNorm_dvd {r lam u v : ℤ}
    (hlam : r ∣ lam ^ 2 + 1) (hker : r ∣ u + v * lam) :
    r ∣ gaussNorm u v := by
  unfold gaussNorm
  obtain ⟨k1, hk1⟩ := hlam
  obtain ⟨k2, hk2⟩ := hker
  refine ⟨(u - v * lam) * k2 + v ^ 2 * k1, ?_⟩
  linear_combination (u - v * lam) * hk2 + v ^ 2 * hk1

end ECDLP.J1728
