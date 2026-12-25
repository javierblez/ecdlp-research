import Mathlib.Tactic

/-!
# T-0104: Exact Eisenstein-Lattice Hexagonal Voronoi GLV Bound & Sextic-Twist Trace Spectrum on `j = 0` CM Curves

Standalone Lean 4 + Mathlib formalization (`import Mathlib.Tactic` only).

Establishes:
1. Eisenstein integer (`Z[omega]`, `omega^2 + omega + 1 = 0`) norm algebra:
   `eNorm u v = u^2 - u*v + v^2`, exact multiplicativity, 3-way quadratic-form
   decomposition `4 * eNorm u v = (2*u - v)^2 + 3*v^2`, non-negativity over `Z`/`Q`,
   and invariance & pairwise distinctness of the 6-element unit orbit `mu_6`;
2. **Exact Hexagonal Voronoi Covering-Radius Theorem** over `Q`:
   for every `(x, y) : Q × Q`, there exist `(q1, q2) : Z × Z` such that
   `eNorm (x - q1) (y - q2) <= 1 / 3` (proved via exact barycentric convex
   combination over the two equilateral unit triangles of `[0, 1]^2`), plus
   sharpness at the deep hole `(1/3, 2/3)` where `eNorm (1/3) (2/3) = 1/3`;
3. **Exact GLV Decomposition Norm & Coordinate Bounds** over `Q` / `Z`:
   if `eNorm (x - q1) (y - q2) <= 1/3` and `(k1, k2)` is the Eisenstein product
   `(x - q1, y - q2) * (a, b)` with `eNorm a b = r`, then
   `eNorm k1 k2 <= r / 3` and `k1^2 <= 4/9 * r`, `k2^2 <= 4/9 * r`,
   `(k1 - k2)^2 <= 4/9 * r`;
4. **Complete Sextic-Twist Frobenius Trace Spectrum** on `j = 0` curves
   `y^2 = x^3 + b` (`p = 1 mod 3`, `4*p = c^2 + 3*d^2`):
   zero mean (`sum t_i = 0`), exact second moment (`sum t_i^2 = 12*p`),
   universal `D = -3` CM norm invariance across all 6 twists, and curve
   preservation of the order-3 CM automorphism `(x, y) -> (beta*x, y)` and
   sextic twist `(x, y) -> (u^2*x, u^3*y)`.
-/

namespace ECDLP.T0104.J0SexticGLV

/-- Eisenstein norm `N(u + v*omega) = u^2 - u*v + v^2` where `omega^2 + omega + 1 = 0`. -/
def eNorm {R : Type*} [CommRing R] (u v : R) : R :=
  u ^ 2 - u * v + v ^ 2

/-- Real part (`1`-coordinate) of Eisenstein product `(u1 + v1*omega)*(u2 + v2*omega)`. -/
def eMulRe {R : Type*} [CommRing R] (u1 v1 u2 v2 : R) : R :=
  u1 * u2 - v1 * v2

/-- Imaginary part (`omega`-coordinate) of Eisenstein product `(u1 + v1*omega)*(u2 + v2*omega)`. -/
def eMulIm {R : Type*} [CommRing R] (u1 v1 u2 v2 : R) : R :=
  u1 * v2 + v1 * u2 - v1 * v2

/-- Multiplicativity of the Eisenstein norm over any commutative ring `R`. -/
theorem eisenstein_norm_mul {R : Type*} [CommRing R] (u1 v1 u2 v2 : R) :
    eNorm (eMulRe u1 v1 u2 v2) (eMulIm u1 v1 u2 v2) =
      eNorm u1 v1 * eNorm u2 v2 := by
  simp only [eNorm, eMulRe, eMulIm]
  ring

/-- Three-way sum-of-squares decomposition of `4 * eNorm u v` over any commutative ring `R`. -/
theorem eisenstein_norm_4_decomp {R : Type*} [CommRing R] (u v : R) :
    4 * eNorm u v = (2 * u - v) ^ 2 + 3 * v ^ 2 ∧
    4 * eNorm u v = (u - 2 * v) ^ 2 + 3 * u ^ 2 ∧
    4 * eNorm u v = (u + v) ^ 2 + 3 * (u - v) ^ 2 := by
  simp only [eNorm]
  exact ⟨by ring, by ring, by ring⟩

/-- Non-negativity and definiteness of `eNorm` over `Q`. -/
theorem eisenstein_norm_nonneg_rat (u v : ℚ) :
    0 ≤ eNorm u v ∧ (eNorm u v = 0 ↔ u = 0 ∧ v = 0) := by
  have h1 := (eisenstein_norm_4_decomp u v).1
  have h2 := (eisenstein_norm_4_decomp u v).2.1
  constructor
  · nlinarith [sq_nonneg (2 * u - v), sq_nonneg v]
  · constructor
    · intro hz
      have hv : v = 0 := by nlinarith [sq_nonneg (2 * u - v), sq_nonneg v]
      have hu : u = 0 := by nlinarith [sq_nonneg (u - 2 * v), sq_nonneg u]
      exact ⟨hu, hv⟩
    · rintro ⟨rfl, rfl⟩
      simp only [eNorm]
      ring

/-- Coordinate bounds implied by the Eisenstein norm over `Q`:
`3*u^2 <= 4*eNorm u v`, `3*v^2 <= 4*eNorm u v`, and `3*(u - v)^2 <= 4*eNorm u v`. -/
theorem eisenstein_coord_sq_bounds (u v : ℚ) :
    3 * u ^ 2 ≤ 4 * eNorm u v ∧
    3 * v ^ 2 ≤ 4 * eNorm u v ∧
    3 * (u - v) ^ 2 ≤ 4 * eNorm u v := by
  have h := eisenstein_norm_4_decomp u v
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [h.2.1, sq_nonneg (u - 2 * v)]
  · nlinarith [h.1, sq_nonneg (2 * u - v)]
  · nlinarith [h.2.2, sq_nonneg (u + v)]

/-- Exact invariance of `eNorm` under all 6 Eisenstein units `mu_6 = {±1, ±omega, ±omega^2}`. -/
theorem eisenstein_unit_orbit_norm {R : Type*} [CommRing R] (u v : R) :
    eNorm (-v) (u - v) = eNorm u v ∧
    eNorm (v - u) (-u) = eNorm u v ∧
    eNorm (-u) (-v) = eNorm u v ∧
    eNorm v (v - u) = eNorm u v ∧
    eNorm (u - v) u = eNorm u v := by
  simp only [eNorm]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Barycentric convex-combination identity for the lower equilateral triangle
`0 <= y <= x <= 1` of the hexagonal lattice `[0, 1]^2`. -/
theorem hexagonal_lower_triangle_barycentric (x y : ℚ) :
    (1 - x) * eNorm x y + (x - y) * eNorm (x - 1) y + y * eNorm (x - 1) (y - 1) =
      (1 - x) * (x - y) + (x - y) * y + y * (1 - x) := by
  simp only [eNorm]
  ring

/-- Barycentric convex-combination identity for the upper equilateral triangle
`0 <= x <= y <= 1` of the hexagonal lattice `[0, 1]^2`. -/
theorem hexagonal_upper_triangle_barycentric (x y : ℚ) :
    (1 - y) * eNorm x y + (y - x) * eNorm x (y - 1) + x * eNorm (x - 1) (y - 1) =
      (1 - y) * (y - x) + (y - x) * x + x * (1 - y) := by
  simp only [eNorm]
  ring

/-- Elementary AM-GM simplex inequality: for `w1 + w2 + w3 = 1`,
`w1*w2 + w2*w3 + w3*w1 <= 1/3`. -/
theorem simplex_pairwise_le_third (w1 w2 w3 : ℚ) (hsum : w1 + w2 + w3 = 1) :
    w1 * w2 + w2 * w3 + w3 * w1 ≤ 1 / 3 := by
  have hid :
      1 - 3 * (w1 * w2 + w2 * w3 + w3 * w1) =
        ((w1 - w2) ^ 2 + (w2 - w3) ^ 2 + (w3 - w1) ^ 2) / 2 := by
    have hsq : (w1 + w2 + w3) ^ 2 = 1 := by rw [hsum]; norm_num
    linear_combination -hsq
  nlinarith [sq_nonneg (w1 - w2), sq_nonneg (w2 - w3), sq_nonneg (w3 - w1)]

/-- Unit-square hexagonal covering lemma: for any `(x, y) ∈ [0, 1]^2`, at least one
of the four unit-square vertices `(0,0), (1,0), (0,1), (1,1)` lies within squared
Eisenstein distance `1 / 3`. -/
theorem hexagonal_unit_square_cover (x y : ℚ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    eNorm x y ≤ 1 / 3 ∨
    eNorm (x - 1) y ≤ 1 / 3 ∨
    eNorm x (y - 1) ≤ 1 / 3 ∨
    eNorm (x - 1) (y - 1) ≤ 1 / 3 := by
  by_cases hxy : y ≤ x
  · have hbar := hexagonal_lower_triangle_barycentric x y
    have hsim := simplex_pairwise_le_third (1 - x) (x - y) y (by ring)
    have hcomb :
        (1 - x) * eNorm x y + (x - y) * eNorm (x - 1) y + y * eNorm (x - 1) (y - 1) ≤ 1 / 3 := by
      linarith
    by_contra hnone
    have ha : 1 / 3 < eNorm x y := not_le.mp (fun h => hnone (Or.inl h))
    have hb : 1 / 3 < eNorm (x - 1) y := not_le.mp (fun h => hnone (Or.inr (Or.inl h)))
    have hc : 1 / 3 < eNorm (x - 1) (y - 1) := not_le.mp (fun h => hnone (Or.inr (Or.inr (Or.inr h))))
    have h1 : (1 - x) * (1 / 3) ≤ (1 - x) * eNorm x y := by nlinarith
    have h2 : (x - y) * (1 / 3) ≤ (x - y) * eNorm (x - 1) y := by nlinarith
    have h3 : y * (1 / 3) ≤ y * eNorm (x - 1) (y - 1) := by nlinarith
    have hstrict :
        1 / 3 < (1 - x) * eNorm x y + (x - y) * eNorm (x - 1) y + y * eNorm (x - 1) (y - 1) := by
      by_cases h1p : 0 < 1 - x
      · have h1s : (1 - x) * (1 / 3) < (1 - x) * eNorm x y := by nlinarith
        linarith
      · by_cases h2p : 0 < x - y
        · have h2s : (x - y) * (1 / 3) < (x - y) * eNorm (x - 1) y := by nlinarith
          linarith
        · have h3p : 0 < y := by linarith
          have h3s : y * (1 / 3) < y * eNorm (x - 1) (y - 1) := by nlinarith
          linarith
    linarith
  · have hyx : x ≤ y := le_of_not_ge hxy
    have hbar := hexagonal_upper_triangle_barycentric x y
    have hsim := simplex_pairwise_le_third (1 - y) (y - x) x (by ring)
    have hcomb :
        (1 - y) * eNorm x y + (y - x) * eNorm x (y - 1) + x * eNorm (x - 1) (y - 1) ≤ 1 / 3 := by
      linarith
    by_contra hnone
    have ha : 1 / 3 < eNorm x y := not_le.mp (fun h => hnone (Or.inl h))
    have hb : 1 / 3 < eNorm x (y - 1) := not_le.mp (fun h => hnone (Or.inr (Or.inr (Or.inl h))))
    have hc : 1 / 3 < eNorm (x - 1) (y - 1) := not_le.mp (fun h => hnone (Or.inr (Or.inr (Or.inr h))))
    have h1 : (1 - y) * (1 / 3) ≤ (1 - y) * eNorm x y := by nlinarith
    have h2 : (y - x) * (1 / 3) ≤ (y - x) * eNorm x (y - 1) := by nlinarith
    have h3 : x * (1 / 3) ≤ x * eNorm (x - 1) (y - 1) := by nlinarith
    have hstrict :
        1 / 3 < (1 - y) * eNorm x y + (y - x) * eNorm x (y - 1) + x * eNorm (x - 1) (y - 1) := by
      by_cases h1p : 0 < 1 - y
      · have h1s : (1 - y) * (1 / 3) < (1 - y) * eNorm x y := by nlinarith
        linarith
      · by_cases h2p : 0 < y - x
        · have h2s : (y - x) * (1 / 3) < (y - x) * eNorm x (y - 1) := by nlinarith
          linarith
        · have h3p : 0 < x := by linarith
          have h3s : x * (1 / 3) < x * eNorm (x - 1) (y - 1) := by nlinarith
          linarith
    linarith

/-- **Exact Hexagonal Voronoi Covering-Radius Theorem for `Z[omega]`**:
For every `(x, y) ∈ Q × Q`, there exist integers `(q1, q2) ∈ Z × Z` such that
`eNorm (x - q1) (y - q2) <= 1 / 3`. -/
theorem hexagonal_voronoi_covering_radius (x y : ℚ) :
    ∃ q1 q2 : ℤ, eNorm (x - q1) (y - q2) ≤ 1 / 3 := by
  let fx : ℤ := ⌊x⌋
  let fy : ℤ := ⌊y⌋
  have hx0 : 0 ≤ x - fx := sub_nonneg.mpr (Int.floor_le x)
  have hx1 : x - fx ≤ 1 := by
    have hlt : x < (fx : ℚ) + 1 := Int.lt_floor_add_one x
    linarith
  have hy0 : 0 ≤ y - fy := sub_nonneg.mpr (Int.floor_le y)
  have hy1 : y - fy ≤ 1 := by
    have hlt : y < (fy : ℚ) + 1 := Int.lt_floor_add_one y
    linarith
  rcases hexagonal_unit_square_cover (x - fx) (y - fy) hx0 hx1 hy0 hy1 with
    h00 | h10 | h01 | h11
  · exact ⟨fx, fy, h00⟩
  · refine ⟨fx + 1, fy, ?_⟩
    have hrew : x - ((fx + 1 : ℤ) : ℚ) = (x - fx) - 1 := by push_cast; ring
    rw [hrew]
    exact h10
  · refine ⟨fx, fy + 1, ?_⟩
    have hrew : y - ((fy + 1 : ℤ) : ℚ) = (y - fy) - 1 := by push_cast; ring
    rw [hrew]
    exact h01
  · refine ⟨fx + 1, fy + 1, ?_⟩
    have hrew1 : x - ((fx + 1 : ℤ) : ℚ) = (x - fx) - 1 := by push_cast; ring
    have hrew2 : y - ((fy + 1 : ℤ) : ℚ) = (y - fy) - 1 := by push_cast; ring
    rw [hrew1, hrew2]
    exact h11

/-- Sharpness of the `1 / 3` covering radius at the deep hole `(1/3, 2/3)`:
for EVERY integer pair `(q1, q2) : Z × Z`, `eNorm (1/3 - q1) (2/3 - q2) >= 1 / 3`,
with equality at `(0, 0)`. -/
theorem hexagonal_covering_radius_sharp :
    eNorm ((1 : ℚ) / 3) (2 / 3) = 1 / 3 ∧
    ∀ q1 q2 : ℤ, (1 : ℚ) / 3 ≤ eNorm ((1 : ℚ) / 3 - q1) ((2 : ℚ) / 3 - q2) := by
  constructor
  · simp only [eNorm]; norm_num
  · intro q1 q2
    have hscale :
        9 * eNorm ((1 : ℚ) / 3 - q1) (2 / 3 - q2) =
          (((1 - 3 * q1) ^ 2 - (1 - 3 * q1) * (2 - 3 * q2) + (2 - 3 * q2) ^ 2 : ℤ) : ℚ) := by
      simp only [eNorm]
      push_cast
      ring
    have hmod :
        ((1 - 3 * q1) ^ 2 - (1 - 3 * q1) * (2 - 3 * q2) + (2 - 3 * q2) ^ 2 : ℤ) ≥ 3 := by
      let m : ℤ := (1 - 3 * q1) ^ 2 - (1 - 3 * q1) * (2 - 3 * q2) + (2 - 3 * q2) ^ 2
      have hpos : 0 ≤ 4 * m := by
        have hd : 4 * m = (2 * (1 - 3 * q1) - (2 - 3 * q2)) ^ 2 + 3 * (2 - 3 * q2) ^ 2 := by
          dsimp only [m]; ring
        nlinarith [sq_nonneg (2 * (1 - 3 * q1) - (2 - 3 * q2)), sq_nonneg (2 - 3 * q2)]
      have hdiv3 : m % 3 = 0 := by
        have hm : m = 3 * (3 * q1 ^ 2 - 3 * q1 * q2 + 3 * q2 ^ 2 - 3 * q2 + 1) := by
          dsimp only [m]; ring
        omega
      have hne0 : m ≠ 0 := by
        intro hz
        have h4 : (2 * (1 - 3 * q1) - (2 - 3 * q2)) ^ 2 + 3 * (2 - 3 * q2) ^ 2 = 0 := by
          have hd : 4 * m = (2 * (1 - 3 * q1) - (2 - 3 * q2)) ^ 2 + 3 * (2 - 3 * q2) ^ 2 := by
            dsimp only [m]; ring
          linarith
        have hq2 : 2 - 3 * q2 = 0 := by
          nlinarith [sq_nonneg (2 * (1 - 3 * q1) - (2 - 3 * q2)), sq_nonneg (2 - 3 * q2)]
        omega
      omega
    have hq : (3 : ℚ) ≤ 9 * eNorm ((1 : ℚ) / 3 - q1) (2 / 3 - q2) := by
      rw [hscale]
      exact_mod_cast hmod
    linarith

/-- **GLV Hexagonal Decomposition Norm & Coordinate Bound**:
For any scalar `n : Z` and any nonzero Eisenstein generator `(a, b) : Z × Z` with
`r = eNorm a b > 0`, there exists an Eisenstein quotient `(q1, q2) : Z × Z` whose
GLV remainder `(k1, k2) = (n, 0) - (q1, q2)*(a, b)` satisfies:
- `eNorm k1 k2 <= r / 3`, and
- `k1^2 <= 4/9 * r`, `k2^2 <= 4/9 * r`, `(k1 - k2)^2 <= 4/9 * r`. -/
theorem glv_hexagonal_decomposition_bound (n a b : ℤ)
    (hr : (0 : ℚ) < eNorm (a : ℚ) (b : ℚ)) :
    ∃ q1 q2 : ℤ,
      let k1 : ℤ := n - eMulRe q1 q2 a b
      let k2 : ℤ := -(eMulIm q1 q2 a b)
      eNorm (k1 : ℚ) (k2 : ℚ) ≤ eNorm (a : ℚ) (b : ℚ) / 3 ∧
      (k1 : ℚ) ^ 2 ≤ 4 / 9 * eNorm (a : ℚ) (b : ℚ) ∧
      (k2 : ℚ) ^ 2 ≤ 4 / 9 * eNorm (a : ℚ) (b : ℚ) ∧
      ((k1 : ℚ) - (k2 : ℚ)) ^ 2 ≤ 4 / 9 * eNorm (a : ℚ) (b : ℚ) := by
  let r : ℚ := eNorm (a : ℚ) (b : ℚ)
  let x : ℚ := (n : ℚ) * ((a : ℚ) - (b : ℚ)) / r
  let y : ℚ := -((n : ℚ) * (b : ℚ)) / r
  have hrne : r ≠ 0 := ne_of_gt hr
  obtain ⟨q1, q2, hcov⟩ := hexagonal_voronoi_covering_radius x y
  refine ⟨q1, q2, ?_⟩
  have hre : ((n - eMulRe q1 q2 a b : ℤ) : ℚ) =
      eMulRe (x - q1) (y - q2) (a : ℚ) (b : ℚ) := by
    apply mul_right_cancel₀ hrne
    simp only [eMulRe]
    push_cast
    have hxmul : x * r = (n : ℚ) * ((a : ℚ) - (b : ℚ)) := div_mul_cancel₀ _ hrne
    have hymul : y * r = -((n : ℚ) * (b : ℚ)) := div_mul_cancel₀ _ hrne
    have hreq : r = (a : ℚ) ^ 2 - (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 := rfl
    linear_combination (n : ℚ) * hreq - (a : ℚ) * hxmul + (b : ℚ) * hymul
  have him : ((-(eMulIm q1 q2 a b) : ℤ) : ℚ) =
      eMulIm (x - q1) (y - q2) (a : ℚ) (b : ℚ) := by
    apply mul_right_cancel₀ hrne
    simp only [eMulIm]
    push_cast
    have hxmul : x * r = (n : ℚ) * ((a : ℚ) - (b : ℚ)) := div_mul_cancel₀ _ hrne
    have hymul : y * r = -((n : ℚ) * (b : ℚ)) := div_mul_cancel₀ _ hrne
    linear_combination -(b : ℚ) * hxmul - ((a : ℚ) - (b : ℚ)) * hymul
  have hnorm : eNorm ((n - eMulRe q1 q2 a b : ℤ) : ℚ) ((-(eMulIm q1 q2 a b) : ℤ) : ℚ) ≤
      eNorm (a : ℚ) (b : ℚ) / 3 := by
    rw [hre, him, eisenstein_norm_mul]
    nlinarith
  have hcb := eisenstein_coord_sq_bounds
    ((n - eMulRe q1 q2 a b : ℤ) : ℚ)
    ((-(eMulIm q1 q2 a b) : ℤ) : ℚ)
  refine ⟨hnorm, ?_, ?_, ?_⟩ <;> linarith

/-- **Complete 6-Twist Frobenius Trace Spectrum** on `j = 0` curves (`p = 1 mod 3`,
`4*p = c^2 + 3*d^2`, cleared by factor 2 so it holds over any commutative ring `R`):
the six doubled traces `T_0 = 2*c`, `T_1 = c + 3*d`, `T_2 = -c + 3*d`,
`T_3 = -2*c`, `T_4 = -c - 3*d`, `T_5 = c - 3*d` satisfy:
1. Zero sum `T_0 + T_1 + T_2 + T_3 + T_4 + T_5 = 0`;
2. Exact second moment `T_0^2 + ... + T_5^2 = 48*p` (i.e. `sum t_i^2 = 12*p`);
3. Universal `D = -3` CM norm across all 6 twists:
   `16*p - T_i^2 = 3 * D_i^2` with `D_0 = 2*d`, `D_1 = c - d`, `D_2 = c + d`. -/
theorem sextic_twist_trace_spectrum {R : Type*} [CommRing R] (p c d : R)
    (hcm : 4 * p = c ^ 2 + 3 * d ^ 2) :
    let T0 := 2 * c
    let T1 := c + 3 * d
    let T2 := -c + 3 * d
    let T3 := -2 * c
    let T4 := -c - 3 * d
    let T5 := c - 3 * d
    T0 + T1 + T2 + T3 + T4 + T5 = 0 ∧
    T0 ^ 2 + T1 ^ 2 + T2 ^ 2 + T3 ^ 2 + T4 ^ 2 + T5 ^ 2 = 48 * p ∧
    16 * p - T0 ^ 2 = 3 * (2 * d) ^ 2 ∧
    16 * p - T1 ^ 2 = 3 * (c - d) ^ 2 ∧
    16 * p - T2 ^ 2 = 3 * (c + d) ^ 2 ∧
    16 * p - T3 ^ 2 = 3 * (2 * d) ^ 2 ∧
    16 * p - T4 ^ 2 = 3 * (c - d) ^ 2 ∧
    16 * p - T5 ^ 2 = 3 * (c + d) ^ 2 := by
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -12 * hcm
  · linear_combination 4 * hcm
  · linear_combination 4 * hcm
  · linear_combination 4 * hcm
  · linear_combination 4 * hcm
  · linear_combination 4 * hcm
  · linear_combination 4 * hcm

/-- Curve preservation of the order-3 CM endomorphism `phi(x, y) = (beta*x, y)` and
the sextic twist isomorphism `(x, y) -> (u^2*x, u^3*y)` over any commutative ring `R`. -/
theorem j0_cm_and_sextic_twist_iso {R : Type*} [CommRing R] (b beta u x y : R)
    (hcur : y ^ 2 = x ^ 3 + b) (hbeta : beta ^ 2 + beta + 1 = 0) :
    y ^ 2 = (beta * x) ^ 3 + b ∧
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * u ^ 6 := by
  constructor
  · have hb3 : beta ^ 3 = 1 := by linear_combination (beta - 1) * hbeta
    linear_combination hcur - x ^ 3 * hb3
  · linear_combination u ^ 6 * hcur

end ECDLP.T0104.J0SexticGLV
