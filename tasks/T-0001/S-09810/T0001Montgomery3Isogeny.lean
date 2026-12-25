import Mathlib.Tactic

/-!
# T-0001: Universal Montgomery 3-Isogeny Family, Fricke Involution & Dual Composition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.Montgomery3Iso`.

For any field `K` (with `char K ≠ 2, 3`) and parameter `α ∈ K` (`α ≠ 0`, `α ≠ ±1`,
`3α ≠ ±1`), defines the universal Montgomery 3-torsion curve:
  `M_{A(α), B} : B * y^2 = x^3 + A(α) * x^2 + x`,
  `A(α)  = -(3 * α^4 + 6 * α^2 - 1) / (4 * α^3)`,
  `A'(α) = (-27 * α^4 + 18 * α^2 + 1) / (4 * α)`,
and the same-`B` Costello-Hisir / Renes 3-isogeny:
  `Φ_α(x, y) = (x * (α*x - 1)^2 / (x - α)^2,
                α * y * (α*x - 1) * (α*x^2 - (3*α^2 - 1)*x + α) / (x - α)^3)`.

Machine-checked theorems (23 total):
1. Exact polynomial factorizations of `A - 2`, `A + 2`, `A^2 - 4`, `A' - 2`, `A' + 2`,
   `(A')^2 - 4` over arbitrary `[CommRing R]`.
2. Exact square ratio `((A')^2 - 4)/(A^2 - 4)` over `[Field K]`, proving
   **automatic full 2-torsion rationality preservation**:
   `IsSquare ((A')^2 - 4) ↔ IsSquare (A^2 - 4)`.
3. Exact rational Fricke involution `α̂ = -1 / (3 * α)`: `α̂̂ = α`, `A(α̂) = A'(α)`,
   `A'(α̂) = A(α)`.
4. **Dual 3-torsion rationality splitting theorem**:
   `(α̂^3 + A' * α̂^2 + α̂) / (α^3 + A * α^2 + α) = (-3) * ((9*α^2 - 1)/(9*α*(α^2 - 1)))^2`,
   proving that when `(α, y_3)` is `K`-rational, the dual 3-torsion point `(α̂, y'_3)` is
   `K`-rational if and only if `IsSquare (-3 : K)` (i.e. `p ≡ 1 (mod 3)` over `F_p`).
5. Montgomery 3-division polynomial root `3 * α^4 + 4 * A * α^3 + 6 * α^2 - 1 = 0`.
6. Unconditional `[CommRing R]` cleared-denominator curve preservation for `Φ_α`.
7. Affine curve preservation `Φ_α(x, y) ∈ M_{A'(α), B}` over `[Field K]`.
8. Negation equivariance `Φ_α(x, -y) = -Φ_α(x, y)` and 2-torsion fixity `Φ_α(0, 0) = (0, 0)`.
9. Exact dual composition `(-Φ_{α̂})(Φ_α(x, y)) = [3](x, y)` (both `x` and `y` coordinates)
   over arbitrary `[Field K]`, with zero coordinate rescaling.
10. Abstract lossless prime-subgroup ECDLP transfer for degree-3 dual isogenies when
    `Nat.Coprime 3 r`.
-/

namespace ECDLP.Montgomery3Iso

/-- Cleared numerator of `4 * α^3 * A(α)`. -/
def A_num {R : Type*} [CommRing R] (a : R) : R :=
  -(3 * a ^ 4 + 6 * a ^ 2 - 1)

/-- Cleared numerator of `4 * α * A'(α)`. -/
def Ap_num {R : Type*} [CommRing R] (a : R) : R :=
  -27 * a ^ 4 + 18 * a ^ 2 + 1

/-- Montgomery curve coefficient `A(α) = -(3*α^4 + 6*α^2 - 1) / (4*α^3)`. -/
def montA {K : Type*} [Field K] (a : K) : K :=
  A_num a / (4 * a ^ 3)

/-- Codomain Montgomery curve coefficient `A'(α) = (-27*α^4 + 18*α^2 + 1) / (4*α)`. -/
def montAp {K : Type*} [Field K] (a : K) : K :=
  Ap_num a / (4 * a)

/-- Exact rational Fricke involution `α̂ = -1 / (3 * α)`. -/
def fricke {K : Type*} [Field K] (a : K) : K :=
  -(1 : K) / (3 * a)

/-- Cleared `x`-numerator of `Φ_α`: `X_n = x * (α * x - 1)^2`. -/
def phiXn {R : Type*} [CommRing R] (a x : R) : R :=
  x * (a * x - 1) ^ 2

/-- Cleared `y`-numerator of same-`B` `Φ_α`:
`Y_n = α * y * (α * x - 1) * (α * x^2 - (3 * α^2 - 1) * x + α)`. -/
def phiYn {R : Type*} [CommRing R] (a x y : R) : R :=
  a * y * (a * x - 1) * (a * x ^ 2 - (3 * a ^ 2 - 1) * x + a)

/-- Affine `x`-coordinate of `Φ_α(x, y)`. -/
def phiX {K : Type*} [Field K] (a x : K) : K :=
  phiXn a x / (x - a) ^ 2

/-- Affine `y`-coordinate of same-`B` `Φ_α(x, y)`. -/
def phiY {K : Type*} [Field K] (a x y : K) : K :=
  phiYn a x y / (x - a) ^ 3

/-- Affine Montgomery curve membership predicate `B * y^2 = x^3 + A * x^2 + x`. -/
def onMont {K : Type*} [Field K] (A B x y : K) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Source factorization `4*α^3*(A - 2) = -(α + 1)^3 * (3*α - 1)` in cleared form. -/
theorem source_sub_two_ring {R : Type*} [CommRing R] (a : R) :
    A_num a - 8 * a ^ 3 = -(a + 1) ^ 3 * (3 * a - 1) := by
  unfold A_num
  ring

/-- Source factorization `4*α^3*(A + 2) = -(α - 1)^3 * (3*α + 1)` in cleared form. -/
theorem source_add_two_ring {R : Type*} [CommRing R] (a : R) :
    A_num a + 8 * a ^ 3 = -(a - 1) ^ 3 * (3 * a + 1) := by
  unfold A_num
  ring

/-- Source Montgomery discriminant factorization `16*α^6*(A^2 - 4) = (α^2 - 1)^3*(9*α^2 - 1)`. -/
theorem source_disc_ring {R : Type*} [CommRing R] (a : R) :
    (A_num a) ^ 2 - 64 * a ^ 6 = (a ^ 2 - 1) ^ 3 * (9 * a ^ 2 - 1) := by
  unfold A_num
  ring

/-- Codomain factorization `4*α*(A' - 2) = -(3*α - 1)^3 * (α + 1)` in cleared form. -/
theorem codom_sub_two_ring {R : Type*} [CommRing R] (a : R) :
    Ap_num a - 8 * a = -(3 * a - 1) ^ 3 * (a + 1) := by
  unfold Ap_num
  ring

/-- Codomain factorization `4*α*(A' + 2) = -(3*α + 1)^3 * (α - 1)` in cleared form. -/
theorem codom_add_two_ring {R : Type*} [CommRing R] (a : R) :
    Ap_num a + 8 * a = -(3 * a + 1) ^ 3 * (a - 1) := by
  unfold Ap_num
  ring

/-- Codomain Montgomery discriminant factorization `16*α^2*((A')^2 - 4) = (α^2 - 1)*(9*α^2 - 1)^3`. -/
theorem codom_disc_ring {R : Type*} [CommRing R] (a : R) :
    (Ap_num a) ^ 2 - 64 * a ^ 2 = (a ^ 2 - 1) * (9 * a ^ 2 - 1) ^ 3 := by
  unfold Ap_num
  ring

/-- Exact Renes/Costello-Hisir relation `A'(α) = α * (A(α) * α - 6 * α^2 + 6)`. -/
theorem montAp_eq_renes {K : Type*} [Field K] (a : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) :
    montAp a = a * (montA a * a - 6 * a ^ 2 + 6) := by
  unfold montAp montA Ap_num A_num
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have hd1 : 4 * a ≠ 0 := mul_ne_zero h4 ha
  have hd3 : 4 * a ^ 3 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 ha)
  field_simp [hd1, hd3]
  ring

/-- Montgomery 3-division polynomial vanishes at `x = α`:
`3 * α^4 + 4 * A(α) * α^3 + 6 * α^2 - 1 = 0`. -/
theorem three_divpoly_root {K : Type*} [Field K] (a : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) :
    3 * a ^ 4 + 4 * montA a * a ^ 3 + 6 * a ^ 2 - 1 = 0 := by
  unfold montA A_num
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have hd3 : 4 * a ^ 3 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 ha)
  field_simp [hd3]
  ring

/-- Exact square ratio for the Montgomery discriminant `A^2 - 4`:
`(A')^2 - 4 = (A^2 - 4) * (α^2 * (9*α^2 - 1) / (α^2 - 1))^2`. -/
theorem disc_square_ratio {K : Type*} [Field K] (a : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0) :
    (montAp a) ^ 2 - 4 =
      ((montA a) ^ 2 - 4) * (a ^ 2 * (9 * a ^ 2 - 1) / (a ^ 2 - 1)) ^ 2 := by
  unfold montAp montA Ap_num A_num
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have hd1 : 4 * a ≠ 0 := mul_ne_zero h4 ha
  have hd3 : 4 * a ^ 3 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 ha)
  field_simp [hd1, hd3, ha2]
  ring

/-- Automatic preservation of full 2-torsion rationality (`IsSquare (A^2 - 4)`)
under Montgomery 3-isogenies. -/
theorem full_two_torsion_preserved {K : Type*} [Field K] (a : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0) (h9 : 9 * a ^ 2 - 1 ≠ 0) :
    IsSquare ((montAp a) ^ 2 - 4) ↔ IsSquare ((montA a) ^ 2 - 4) := by
  set c : K := a ^ 2 * (9 * a ^ 2 - 1) / (a ^ 2 - 1)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) h9) ha2
  have hrat : (montAp a) ^ 2 - 4 = ((montA a) ^ 2 - 4) * c ^ 2 :=
    disc_square_ratio a h2 ha ha2
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s / c, ?_⟩
    have hmul : ((montA a) ^ 2 - 4) * c ^ 2 = s * s := by
      rw [← hrat, hs]
    field_simp [hc]
    linear_combination hmul
  · rintro ⟨s, hs⟩
    refine ⟨s * c, ?_⟩
    rw [hrat, hs]
    ring

/-- The rational Fricke map `α̂ = -1 / (3 * α)` is an exact involution. -/
theorem fricke_involutive {K : Type*} [Field K] (a : K)
    (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) :
    fricke (fricke a) = a := by
  unfold fricke
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  field_simp [h3, ha, h3a]

/-- Fricke duality on curve coefficients: `A(α̂) = A'(α)` identically. -/
theorem fricke_montA_eq_montAp {K : Type*} [Field K] (a : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) :
    montA (fricke a) = montAp a := by
  unfold montA montAp fricke A_num Ap_num
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  field_simp [h4, h3, ha, h3a]
  ring

/-- Double Fricke duality recovers the original curve coefficient: `A'(α̂) = A(α)`. -/
theorem fricke_montAp_eq_montA {K : Type*} [Field K] (a : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) :
    montAp (fricke a) = montA a := by
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  have hfa : fricke a ≠ 0 := by
    unfold fricke
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) h3a
  rw [← fricke_montA_eq_montAp (fricke a) h2 h3 hfa, fricke_involutive a h3 ha]

/-- Exact ratio between the dual 3-torsion curve RHS at `x = α̂` and the source 3-torsion
curve RHS at `x = α`:
`α̂^3 + A'*α̂^2 + α̂ = (-3) * ((9*α^2 - 1) / (9*α*(α^2 - 1)))^2 * (α^3 + A*α^2 + α)`. -/
theorem dual_kernel_y2_ratio {K : Type*} [Field K] (a : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (ha2 : a ^ 2 - 1 ≠ 0) :
    (fricke a) ^ 3 + montAp a * (fricke a) ^ 2 + fricke a =
      (-3 : K) * ((9 * a ^ 2 - 1) / (9 * a * (a ^ 2 - 1))) ^ 2 *
        (a ^ 3 + montA a * a ^ 2 + a) := by
  unfold fricke montA montAp A_num Ap_num
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by ring
    rw [this]
    exact mul_ne_zero h3 h3
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  have hd1 : 4 * a ≠ 0 := mul_ne_zero h4 ha
  have hd3 : 4 * a ^ 3 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 ha)
  have h9aa : 9 * a * (a ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero h9 ha) ha2
  field_simp [h3, h4, h9, ha, h3a, hd1, hd3, h9aa]
  ring

/-- **Dual 3-torsion rationality splitting theorem**:
if `(α, y3)` is a `K`-rational 3-torsion point on `M_{A(α), B}` (`y3 ≠ 0`), then the
dual kernel generator `(α̂, y'_3)` on `M_{A'(α), B}` is `K`-rational if and only if
`-3` is a square in `K` (i.e. `μ_3 ⊂ K*`, or `p ≡ 1 (mod 3)` over `F_p`). -/
theorem dual_three_torsion_iff_neg_three_sq {K : Type*} [Field K] (a B y3 : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hB : B ≠ 0) (hy3 : y3 ≠ 0)
    (ha2 : a ^ 2 - 1 ≠ 0) (h9a : 9 * a ^ 2 - 1 ≠ 0)
    (hK : onMont (montA a) B a y3) :
    IsSquare (((fricke a) ^ 3 + montAp a * (fricke a) ^ 2 + fricke a) / B) ↔
      IsSquare (-3 : K) := by
  unfold onMont at hK
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by ring
    rw [this]
    exact mul_ne_zero h3 h3
  set c : K := (9 * a ^ 2 - 1) / (9 * a * (a ^ 2 - 1)) * y3
  have h9aa : 9 * a * (a ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero h9 ha) ha2
  have hc : c ≠ 0 := mul_ne_zero (div_ne_zero h9a h9aa) hy3
  have hval : ((fricke a) ^ 3 + montAp a * (fricke a) ^ 2 + fricke a) / B = (-3 : K) * c ^ 2 := by
    rw [dual_kernel_y2_ratio a h2 h3 ha ha2, ← hK]
    change ((-3 : K) * ((9 * a ^ 2 - 1) / (9 * a * (a ^ 2 - 1))) ^ 2 * (B * y3 ^ 2)) / B =
      (-3 : K) * ((9 * a ^ 2 - 1) / (9 * a * (a ^ 2 - 1)) * y3) ^ 2
    field_simp [hB, h9aa]
  rw [hval]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s / c, ?_⟩
    field_simp [hc]
    linear_combination hs
  · rintro ⟨s, hs⟩
    refine ⟨s * c, ?_⟩
    rw [hs]
    ring

/-- **Unconditional `[CommRing R]` cleared-denominator curve preservation for `Φ_α`**:
assuming `4 * α^3 * (B * y^2) = 4 * α^3 * (x^3 + x) + A_num(α) * x^2`, proves
`4 * α * B * Y_n^2 = 4 * α * (X_n^3 + X_n * d^4) + Ap_num(α) * X_n^2 * d^2`
where `d = x - α`. -/
theorem phi3_cleared_curve_preservation {R : Type*} [CommRing R] (a B x y : R)
    (hcur : 4 * a ^ 3 * (B * y ^ 2) = 4 * a ^ 3 * (x ^ 3 + x) + A_num a * x ^ 2) :
    4 * a * (B * (phiYn a x y) ^ 2) =
      4 * a * ((phiXn a x) ^ 3 + phiXn a x * (x - a) ^ 4) +
        Ap_num a * (phiXn a x) ^ 2 * (x - a) ^ 2 := by
  unfold phiYn phiXn A_num Ap_num at *
  have hkey :
      4 * a * (B * (a * y * (a * x - 1) * (a * x ^ 2 - (3 * a ^ 2 - 1) * x + a)) ^ 2) -
        (4 * a * ((x * (a * x - 1) ^ 2) ^ 3 + x * (a * x - 1) ^ 2 * (x - a) ^ 4) +
          (-27 * a ^ 4 + 18 * a ^ 2 + 1) * (x * (a * x - 1) ^ 2) ^ 2 * (x - a) ^ 2) =
      ((a * x - 1) * (a * x ^ 2 - (3 * a ^ 2 - 1) * x + a)) ^ 2 *
        (4 * a ^ 3 * (B * y ^ 2) - (4 * a ^ 3 * (x ^ 3 + x) + -(3 * a ^ 4 + 6 * a ^ 2 - 1) * x ^ 2)) := by
    ring
  rw [hcur, sub_self, mul_zero] at hkey
  exact sub_eq_zero.mp hkey

/-- Field-level affine curve preservation: `Φ_α` maps `M_{A(α), B}` into `M_{A'(α), B}`
preserving the twist coefficient `B` identically. -/
theorem phi3_field_curve_preservation {K : Type*} [Field K] (a B x y : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hdx : x - a ≠ 0)
    (hP : onMont (montA a) B x y) :
    onMont (montAp a) B (phiX a x) (phiY a x y) := by
  unfold onMont montA montAp phiX phiY at *
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have hd1 : 4 * a ≠ 0 := mul_ne_zero h4 ha
  have hd3 : 4 * a ^ 3 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 ha)
  have hcur : 4 * a ^ 3 * (B * y ^ 2) = 4 * a ^ 3 * (x ^ 3 + x) + A_num a * x ^ 2 := by
    have hmul : 4 * a ^ 3 * (B * y ^ 2) = 4 * a ^ 3 * (x ^ 3 + A_num a / (4 * a ^ 3) * x ^ 2 + x) :=
      congrArg (fun t => 4 * a ^ 3 * t) hP
    rw [hmul]
    field_simp [hd3]
    ring
  have hcl := phi3_cleared_curve_preservation a B x y hcur
  field_simp [hd1, hdx]
  linear_combination hcl

/-- Negation equivariance of `Φ_α`: `Φ_α(x, -y) = (x', -y')`. -/
theorem phi3_neg_equivariant {K : Type*} [Field K] (a x y : K) :
    phiY a x (-y) = -phiY a x y := by
  unfold phiY phiYn
  ring

/-- `Φ_α` fixes the rational 2-torsion point `(0, 0)`. -/
theorem phi3_two_torsion_fixed {K : Type*} [Field K] (a : K) :
    phiX a 0 = 0 ∧ phiY a 0 0 = 0 := by
  unfold phiX phiY phiXn phiYn
  constructor <;> ring

/-- Exact affine Montgomery doubling `x`-coordinate on `B * y^2 = x^3 + A * x^2 + x`:
`x(2P) = (x^2 - 1)^2 / (4 * x * (x^2 + A * x + 1))`. -/
def montDblX {K : Type*} [Field K] (A x : K) : K :=
  (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1))

/-- Exact affine Montgomery doubling `y`-coordinate (using `λ_2 = (3x^2 + 2Ax + 1)/(2By)`):
`y(2P) = λ_2 * (x - x(2P)) - y`. -/
def montDblY {K : Type*} [Field K] (A B x y : K) : K :=
  ((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) * (x - montDblX A x) - y

/-- Exact affine Montgomery chord addition `x(P + Q) = B * ((y2 - y1)/(x2 - x1))^2 - A - x1 - x2`. -/
def montAddX {K : Type*} [Field K] (A B x1 y1 x2 y2 : K) : K :=
  B * ((y2 - y1) / (x2 - x1)) ^ 2 - A - x1 - x2

/-- Exact affine Montgomery chord addition `y(P + Q) = ((y2 - y1)/(x2 - x1)) * (x1 - x3) - y1`. -/
def montAddY {K : Type*} [Field K] (A B x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) * (x1 - montAddX A B x1 y1 x2 y2) - y1

/-- Exact `x`-coordinate of `[3]P` on Montgomery curve `B * y^2 = x^3 + A * x^2 + x`
via the Montgomery 3-division polynomial `ψ_3(x) = 3*x^4 + 4*A*x^3 + 6*x^2 - 1`:
`x(3P) = x * (x^4 - 6*x^2 - 4*A*x - 3)^2 / (3*x^4 + 4*A*x^3 + 6*x^2 - 1)^2`. -/
def montTriX {K : Type*} [Field K] (A x : K) : K :=
  x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 / (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) ^ 2

/-- Exact `y`-coordinate of `[3]P` on `B * y^2 = x^3 + A * x^2 + x` from the chord `P + 2P`. -/
def montTriY {K : Type*} [Field K] (A B x y : K) : K :=
  montAddY A B x y (montDblX A x) (montDblY A B x y)

/-- Verification that `montTriX` equals the chord addition `x(P + 2P)` on `B * y^2 = x^3 + A * x^2 + x`. -/
theorem montTriX_eq_add_x {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hB : B ≠ 0) (hy : y ≠ 0) (hx : x ≠ 0)
    (hcur : onMont A B x y)
    (hpsi : 3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1 ≠ 0) :
    montAddX A B x y (montDblX A x) (montDblY A B x y) = montTriX A x := by
  unfold onMont at hcur
  have hQ : x ^ 2 + A * x + 1 ≠ 0 := by
    intro h0
    have hby : B * y ^ 2 = 0 := by
      calc
        B * y ^ 2 = x ^ 3 + A * x ^ 2 + x := hcur
        _ = x * (x ^ 2 + A * x + 1) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact mul_ne_zero hB (pow_ne_zero 2 hy) hby
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h8c : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 4 := by ring
    rw [this]
    exact mul_ne_zero h2 h4
  have hQ' : 1 + x * A + x ^ 2 ≠ 0 := by
    intro h0
    apply hQ
    linear_combination h0
  have hC : x ^ 3 + A * x ^ 2 + x ≠ 0 := by
    rw [← hcur]
    exact mul_ne_zero hB (pow_ne_zero 2 hy)
  have hden2 : 4 * x * (x ^ 2 + A * x + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hx) hQ
  have hdx : montDblX A x - x =
      -(3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) / (4 * x * (x ^ 2 + A * x + 1)) := by
    unfold montDblX
    rw [eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]
    ring
  have hdy : montDblY A B x y - y =
      ((3 * x ^ 2 + 2 * A * x + 1) * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) -
        16 * x * (x ^ 2 + A * x + 1) * (x ^ 3 + A * x ^ 2 + x)) /
      (8 * B * y * x * (x ^ 2 + A * x + 1)) := by
    unfold montDblY
    have hsub : x - montDblX A x = (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) / (4 * x * (x ^ 2 + A * x + 1)) := by
      linear_combination -hdx
    rw [hsub]
    have h8 : 8 * B * y * x * (x ^ 2 + A * x + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8c hB) hy) hx) hQ
    rw [eq_div_iff h8, sub_mul, sub_mul, div_mul_div_comm]
    have hmul8 : (2 * B * y) * (4 * x * (x ^ 2 + A * x + 1)) =
        8 * B * y * x * (x ^ 2 + A * x + 1) := by ring
    rw [hmul8, div_mul_cancel₀ _ h8]
    linear_combination -16 * x * (x ^ 2 + A * x + 1) * hcur
  set N : K := (3 * x ^ 2 + 2 * A * x + 1) * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) -
    16 * x * (x ^ 2 + A * x + 1) * (x ^ 3 + A * x ^ 2 + x)
  set psi : K := 3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1
  have hlam : (montDblY A B x y - y) / (montDblX A x - x) = -N / (2 * B * y * psi) := by
    rw [hdy, hdx]
    have h8 : 8 * B * y * x * (x ^ 2 + A * x + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8c hB) hy) hx) hQ
    have hdn : -psi / (4 * x * (x ^ 2 + A * x + 1)) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hpsi) hden2
    have h2Byp : 2 * B * y * psi ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hB) hy) hpsi
    rw [div_eq_div_iff hdn h2Byp, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff h8 hden2]
    ring
  have hsq : B * (-N / (2 * B * y * psi)) ^ 2 = N ^ 2 / (4 * (x ^ 3 + A * x ^ 2 + x) * psi ^ 2) := by
    rw [← hcur]
    have h2Byp : 2 * B * y * psi ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hB) hy) hpsi
    have hden_r : 4 * (B * y ^ 2) * psi ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h4 (mul_ne_zero hB (pow_ne_zero 2 hy))) (pow_ne_zero 2 hpsi)
    rw [div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 h2Byp) hden_r]
    ring
  unfold montAddX montTriX
  rw [hlam, hsq]
  unfold montDblX
  have hD : 4 * x * (x ^ 2 + A * x + 1) * psi ^ 2 ≠ 0 :=
    mul_ne_zero hden2 (pow_ne_zero 2 hpsi)
  have hC_eq : 4 * (x ^ 3 + A * x ^ 2 + x) * psi ^ 2 = 4 * x * (x ^ 2 + A * x + 1) * psi ^ 2 := by
    ring
  rw [hC_eq]
  apply mul_right_cancel₀ hD
  have h1 : N ^ 2 / (4 * x * (x ^ 2 + A * x + 1) * psi ^ 2) *
      (4 * x * (x ^ 2 + A * x + 1) * psi ^ 2) = N ^ 2 :=
    div_mul_cancel₀ _ hD
  have h2d : (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) *
      (4 * x * (x ^ 2 + A * x + 1) * psi ^ 2) = (x ^ 2 - 1) ^ 2 * psi ^ 2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hden2]
  have h3d : x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 / psi ^ 2 *
      (4 * x * (x ^ 2 + A * x + 1) * psi ^ 2) =
      x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 * (4 * x * (x ^ 2 + A * x + 1)) := by
    rw [mul_comm (4 * x * (x ^ 2 + A * x + 1)) (psi ^ 2), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hpsi)]
  rw [sub_mul, sub_mul, sub_mul, h1, h2d, h3d]
  dsimp only [N, psi]
  ring

/-- **Dual 3-isogeny composition (`x`-coordinate)**:
`Φ_{α̂}(Φ_α(x, y)).x = x(3P)` identically over any field `K` (with `char K ≠ 2, 3`). -/
theorem phi3_dual_comp_x {K : Type*} [Field K] (a x : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0)
    (hdx : x - a ≠ 0)
    (hpsi : 3 * x ^ 4 + 4 * montA a * x ^ 3 + 6 * x ^ 2 - 1 ≠ 0) :
    phiX (fricke a) (phiX a x) = montTriX (montA a) x := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
  have hd3 : 4 * a ^ 3 ≠ 0 := mul_ne_zero h4 ha3
  have hpsi_eq :
      3 * x ^ 4 + 4 * montA a * x ^ 3 + 6 * x ^ 2 - 1 =
      (x - a) * (3 * a * x * (a * x - 1) ^ 2 + (x - a) ^ 2) / a ^ 3 := by
    unfold montA A_num
    field_simp [hd3, ha3]
    ring
  have hf1_eq :
      x ^ 4 - 6 * x ^ 2 - 4 * montA a * x - 3 =
      (a * x - 1) * (x * (a * x - 1) ^ 2 + 3 * a * (x - a) ^ 2) / a ^ 3 := by
    unfold montA A_num
    field_simp [hd3, ha3]
    ring
  have hden_inner : 3 * a * x * (a * x - 1) ^ 2 + (x - a) ^ 2 ≠ 0 := by
    intro h0
    apply hpsi
    rw [hpsi_eq, h0, mul_zero, zero_div]
  have h_sub : phiX a x - fricke a =
      (3 * a * x * (a * x - 1) ^ 2 + (x - a) ^ 2) / (3 * a * (x - a) ^ 2) := by
    unfold phiX phiXn fricke
    field_simp [h3a, hdx]
    ring
  have h_axm1 : fricke a * phiX a x - 1 =
      -(x * (a * x - 1) ^ 2 + 3 * a * (x - a) ^ 2) / (3 * a * (x - a) ^ 2) := by
    unfold phiX phiXn fricke
    field_simp [h3a, hdx]
    ring
  rw [phiX, phiXn, h_sub, h_axm1]
  unfold montTriX
  rw [hpsi_eq, hf1_eq]
  unfold phiX phiXn
  field_simp [h3, ha, h3a, ha3, hdx, hden_inner]

/-- **Dual 3-isogeny composition (`y`-coordinate)**:
`(-Φ_{α̂})(Φ_α(x, y)).y = y(3P)` (equivalently `Φ_{α̂}(Φ_α(x, y)) = [-3](x, y)`)
over any field `K` (with `char K ≠ 2, 3`), with zero coordinate rescaling. -/
theorem phi3_dual_comp_y {K : Type*} [Field K] (a B x y : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0)
    (hB : B ≠ 0) (hy : y ≠ 0) (hx : x ≠ 0) (hdx : x - a ≠ 0)
    (hcur : onMont (montA a) B x y)
    (hpsi : 3 * x ^ 4 + 4 * montA a * x ^ 3 + 6 * x ^ 2 - 1 ≠ 0) :
    -phiY (fricke a) (phiX a x) (phiY a x y) = montTriY (montA a) B x y := by
  set A : K := montA a
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h8c : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 4 := by ring
    rw [this]
    exact mul_ne_zero h2 h4
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by ring
    rw [this]
    exact mul_ne_zero h3 h3
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
  have ha6 : a ^ 6 ≠ 0 := pow_ne_zero 6 ha
  have hd3 : 4 * a ^ 3 ≠ 0 := mul_ne_zero h4 ha3
  have hQ : x ^ 2 + A * x + 1 ≠ 0 := by
    intro h0
    have hby : B * y ^ 2 = 0 := by
      calc
        B * y ^ 2 = x ^ 3 + A * x ^ 2 + x := hcur
        _ = x * (x ^ 2 + A * x + 1) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact mul_ne_zero hB (pow_ne_zero 2 hy) hby
  have hQ' : 1 + x * A + x ^ 2 ≠ 0 := by
    intro h0
    apply hQ
    linear_combination h0
  have hC : x ^ 3 + A * x ^ 2 + x ≠ 0 := by
    rw [← hcur]
    exact mul_ne_zero hB (pow_ne_zero 2 hy)
  have hden2 : 4 * x * (x ^ 2 + A * x + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hx) hQ
  -- Step 1: Closed-form expression for montTriY A B x y in terms of A, x, y
  have hdx_dbl : montDblX A x - x =
      -(3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) / (4 * x * (x ^ 2 + A * x + 1)) := by
    unfold montDblX
    rw [eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]
    ring
  have hdy_dbl : montDblY A B x y - y =
      ((3 * x ^ 2 + 2 * A * x + 1) * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) -
        16 * x * (x ^ 2 + A * x + 1) * (x ^ 3 + A * x ^ 2 + x)) /
      (8 * B * y * x * (x ^ 2 + A * x + 1)) := by
    unfold montDblY
    have hsub : x - montDblX A x = (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) / (4 * x * (x ^ 2 + A * x + 1)) := by
      linear_combination -hdx_dbl
    rw [hsub]
    have h8 : 8 * B * y * x * (x ^ 2 + A * x + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8c hB) hy) hx) hQ
    rw [eq_div_iff h8, sub_mul, sub_mul, div_mul_div_comm]
    have hmul8 : (2 * B * y) * (4 * x * (x ^ 2 + A * x + 1)) =
        8 * B * y * x * (x ^ 2 + A * x + 1) := by ring
    rw [hmul8, div_mul_cancel₀ _ h8]
    have hc : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x := hcur
    linear_combination -16 * x * (x ^ 2 + A * x + 1) * hc
  set N : K := (3 * x ^ 2 + 2 * A * x + 1) * (3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1) -
    16 * x * (x ^ 2 + A * x + 1) * (x ^ 3 + A * x ^ 2 + x)
  set psi : K := 3 * x ^ 4 + 4 * A * x ^ 3 + 6 * x ^ 2 - 1
  have hlam : (montDblY A B x y - y) / (montDblX A x - x) = -N / (2 * B * y * psi) := by
    rw [hdy_dbl, hdx_dbl]
    have h8 : 8 * B * y * x * (x ^ 2 + A * x + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8c hB) hy) hx) hQ
    have hdn : -psi / (4 * x * (x ^ 2 + A * x + 1)) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hpsi) hden2
    have h2Byp : 2 * B * y * psi ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hB) hy) hpsi
    rw [div_eq_div_iff hdn h2Byp, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff h8 hden2]
    ring
  have haddX : montAddX A B x y (montDblX A x) (montDblY A B x y) = montTriX A x :=
    montTriX_eq_add_x A B x y h2 hB hy hx hcur hpsi
  have hrhs : montTriY A B x y =
      y * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) *
        (x ^ 8 + 4 * A * x ^ 7 + 28 * x ^ 6 + 28 * A * x ^ 5 +
         (16 * A ^ 2 + 6) * x ^ 4 + 28 * A * x ^ 3 + 28 * x ^ 2 + 4 * A * x + 1) /
      psi ^ 3 := by
    unfold montTriY montAddY
    rw [haddX, hlam]
    unfold montTriX
    have hBy_elim :
        (-N / (2 * B * y * psi)) * (x - x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2 / psi ^ 2) =
        y * (-N * (x * psi ^ 2 - x * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) ^ 2)) /
          (2 * (x ^ 3 + A * x ^ 2 + x) * psi ^ 3) := by
      rw [← hcur]
      field_simp [h2, hB, hy, hpsi]
    rw [hBy_elim]
    have hD3 : 2 * (x ^ 3 + A * x ^ 2 + x) * psi ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2 hC) (pow_ne_zero 3 hpsi)
    apply mul_right_cancel₀ hD3
    rw [sub_mul, div_mul_cancel₀ _ hD3]
    have hR :
        y * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) *
          (x ^ 8 + 4 * A * x ^ 7 + 28 * x ^ 6 + 28 * A * x ^ 5 +
           (16 * A ^ 2 + 6) * x ^ 4 + 28 * A * x ^ 3 + 28 * x ^ 2 + 4 * A * x + 1) / psi ^ 3 *
        (2 * (x ^ 3 + A * x ^ 2 + x) * psi ^ 3) =
        y * (x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3) *
          (x ^ 8 + 4 * A * x ^ 7 + 28 * x ^ 6 + 28 * A * x ^ 5 +
           (16 * A ^ 2 + 6) * x ^ 4 + 28 * A * x ^ 3 + 28 * x ^ 2 + 4 * A * x + 1) *
        (2 * (x ^ 3 + A * x ^ 2 + x)) := by
      rw [mul_comm (2 * (x ^ 3 + A * x ^ 2 + x)) (psi ^ 3), ← mul_assoc,
          div_mul_cancel₀ _ (pow_ne_zero 3 hpsi)]
    rw [hR]
    dsimp only [N, psi]
    ring
  -- Step 2: Factor the three A-dependent polynomials in hrhs over a^3 / a^6
  have hpsi_eq :
      psi = (x - a) * (3 * a * x * (a * x - 1) ^ 2 + (x - a) ^ 2) / a ^ 3 := by
    change 3 * x ^ 4 + 4 * montA a * x ^ 3 + 6 * x ^ 2 - 1 = _
    unfold montA A_num
    field_simp [hd3, ha3]
    ring
  have hf1_eq :
      x ^ 4 - 6 * x ^ 2 - 4 * A * x - 3 =
      (a * x - 1) * (x * (a * x - 1) ^ 2 + 3 * a * (x - a) ^ 2) / a ^ 3 := by
    change x ^ 4 - 6 * x ^ 2 - 4 * montA a * x - 3 = _
    unfold montA A_num
    field_simp [hd3, ha3]
    ring
  have hf2_eq :
      x ^ 8 + 4 * A * x ^ 7 + 28 * x ^ 6 + 28 * A * x ^ 5 +
        (16 * A ^ 2 + 6) * x ^ 4 + 28 * A * x ^ 3 + 28 * x ^ 2 + 4 * A * x + 1 =
      (a * x ^ 2 - (3 * a ^ 2 - 1) * x + a) *
        (a * (x * (a * x - 1) ^ 2) ^ 2 - (3 * a ^ 2 - 1) * x * (a * x - 1) ^ 2 * (x - a) ^ 2 +
         a * (x - a) ^ 4) / a ^ 6 := by
    change x ^ 8 + 4 * montA a * x ^ 7 + 28 * x ^ 6 + 28 * montA a * x ^ 5 +
        (16 * (montA a) ^ 2 + 6) * x ^ 4 + 28 * montA a * x ^ 3 + 28 * x ^ 2 + 4 * montA a * x + 1 = _
    unfold montA A_num
    field_simp [hd3, ha3, ha6]
    ring
  have hden_inner : 3 * a * x * (a * x - 1) ^ 2 + (x - a) ^ 2 ≠ 0 := by
    intro h0
    apply hpsi
    change psi = 0
    rw [hpsi_eq, h0, mul_zero, zero_div]
  -- Step 3: Simplify LHS = -phiY (fricke a) (phiX a x) (phiY a x y)
  have h_sub : phiX a x - fricke a =
      (3 * a * x * (a * x - 1) ^ 2 + (x - a) ^ 2) / (3 * a * (x - a) ^ 2) := by
    unfold phiX phiXn fricke
    field_simp [h3a, hdx]
    ring
  have h_axm1 : fricke a * phiX a x - 1 =
      -(x * (a * x - 1) ^ 2 + 3 * a * (x - a) ^ 2) / (3 * a * (x - a) ^ 2) := by
    unfold phiX phiXn fricke
    field_simp [h3a, hdx]
    ring
  have h_quad :
      fricke a * (phiX a x) ^ 2 - (3 * (fricke a) ^ 2 - 1) * phiX a x + fricke a =
      -(a * (x * (a * x - 1) ^ 2) ^ 2 -
        (3 * a ^ 2 - 1) * x * (a * x - 1) ^ 2 * (x - a) ^ 2 +
        a * (x - a) ^ 4) / (3 * a ^ 2 * (x - a) ^ 4) := by
    unfold phiX phiXn fricke
    field_simp [h3, h9, ha, h3a, hdx]
    ring
  rw [hrhs, hpsi_eq, hf1_eq, hf2_eq]
  rw [phiY, phiYn, h_sub, h_axm1, h_quad]
  unfold phiY phiYn fricke
  field_simp [h3, ha, h3a, ha3, ha6, hdx, hden_inner]

/-- **Lossless prime-subgroup ECDLP transfer for degree-3 dual isogenies**:
if `φ : G₁ →+ G₂` and `ψ : G₂ →+ G₁` satisfy `ψ(φ(x)) = 3 • x`, and `r • P = 0`
with `Nat.Coprime 3 r`, then `φ(Q) = k • φ(P)` implies `Q = k • P` whenever `r • Q = 0`. -/
theorem ecdlp_transfer_deg3 {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) (ψ : G₂ →+ G₁) (hdual : ∀ x : G₁, ψ (φ x) = 3 • x)
    (r : ℕ) (hcop : Nat.Coprime 3 r) (P Q : G₁) (k : ℕ)
    (hP : r • P = 0) (hQ : r • Q = 0)
    (himg : φ Q = k • φ P) :
    Q = k • P := by
  have h3 : 3 • (Q - k • P) = 0 := by
    have h1 : ψ (φ (Q - k • P)) = 0 := by
      rw [map_sub, map_nsmul, himg, sub_self, map_zero]
    rw [hdual] at h1
    exact h1
  have hr : r • (Q - k • P) = 0 := by
    rw [smul_sub, hQ, smul_comm, hP, smul_zero, sub_self]
  have hgcd : (Nat.gcd 3 r) • (Q - k • P) = 0 := by
    have huv := Nat.gcd_eq_gcd_ab 3 r
    have h3z : ((3 : ℕ) : ℤ) • (Q - k • P) = 0 := by
      rw [natCast_zsmul]
      exact h3
    have hrz : (r : ℤ) • (Q - k • P) = 0 := by
      rw [natCast_zsmul]
      exact hr
    have hgz : ((Nat.gcd 3 r : ℕ) : ℤ) • (Q - k • P) = 0 := by
      rw [huv, add_smul, mul_comm ((3 : ℕ) : ℤ) (Nat.gcdA 3 r), mul_smul, h3z, smul_zero,
          mul_comm (r : ℤ) (Nat.gcdB 3 r), mul_smul, hrz, smul_zero, add_zero]
    rwa [natCast_zsmul] at hgz
  rw [hcop.gcd_eq_one, one_smul] at hgcd
  exact sub_eq_zero.mp hgcd

end ECDLP.Montgomery3Iso
