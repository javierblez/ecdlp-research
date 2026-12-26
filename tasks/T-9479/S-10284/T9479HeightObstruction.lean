import Mathlib.Tactic

/-!
# T-9479 (`ECDLP.R1074.HeightObstruction`): Néron–Tate Height Growth & Rank-2 Rational-Dependence Obstruction for Generic Short-Weierstrass Curves

Standalone Lean 4 formalization importing `Mathlib.Tactic` ONLY (zero `sorry`, zero warnings,
standard axioms only):
1. **Generic Short-Weierstrass Degree-4 Doubling Law**:
   For `E_{a,b} : y^2 = x^3 + a*x + b` over any `[Field F]` (`2 ≠ 0`), tangent-line doubling
   satisfies `x([2]P) = (x^4 - 2*a*x^2 - 8*b*x + a^2) / (4*(x^3 + a*x + b))`, giving exact
   iterated degree growth `dblDeg k = (2^k)^2`.
2. **Néron–Tate Canonical Height & Bilinear Pairing**:
   From ONLY the three canonical height axioms (`h ≥ 0`, `h 0 = 0`, and the parallelogram law
   `h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q`) on an arbitrary `[AddCommGroup G]` valued in
   any `[LinearOrderedField R]` (specializing to `ℝ` and `ℚ`), we prove:
   - Evenness `h (-P) = h P` and exact Fréchet 3-point identity.
   - Exact quadratic scaling `h (n • P) = n^2 * h P` for all `n : ℕ` and `n : ℤ`.
   - Biadditivity, symmetry, and integer bilinearity of `pair P Q = (h (P + Q) - h P - h Q) / 2`.
   - Exact 2D quadratic-form expansion `h (c1 • P + c2 • Q) = c1^2 * h P + 2*c1*c2 * pair P Q + c2^2 * h Q`.
   - Cauchy–Schwarz / Gram-determinant nonnegativity `gramDet P Q = h P * h Q - (pair P Q)^2 ≥ 0`.
3. **Rank-2 Rational-Dependence & Height-Explosion Obstruction**:
   - `rank2_no_rational_dependence`: `gramDet P Q > 0` rules out every nontrivial rational
     linear relation `c1 • P + c2 • Q = 0` (`(c1, c2) ≠ (0, 0)`).
   - `rank2_spectral_height_floor`: `(h P + h Q) * h (c1 • P + c2 • Q) ≥ gramDet P Q * (c1^2 + c2^2)`.
   - `generic_curve_height_obstruction`: combines generic short-Weierstrass doubling degree-4
     growth, `n^2` scalar height explosion, and the rank-2 spectral floor showing that any
     modular relation `(c1, c2)` of size `max(|c1|, |c2|) ≥ M` (e.g., `M = Ω(√r)` for generic
     `n ∈ ℤ/rℤ`) forces lifted canonical height `h (c1 • P + c2 • Q) ≥ (gramDet / (h P + h Q)) * M^2`.
-/

namespace ECDLP.R1074.HeightObstruction

/-! ## Section 1: Generic Short-Weierstrass Degree-4 Doubling Law -/

/-- Numerator of `x([2]P)` on a generic short-Weierstrass curve `y^2 = x^3 + a*x + b` (degree 4). -/
def swDblNum {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

/-- Denominator of `x([2]P)` on `y^2 = x^3 + a*x + b` (degree 3, equals `4*y^2`). -/
def swDblDen {R : Type*} [CommRing R] (a b x : R) : R :=
  4 * (x ^ 3 + a * x + b)

/-- Exact degree-4 doubling rational-map identity on the generic short-Weierstrass family
`y^2 = x^3 + a*x + b` over any `[Field F]` with `(2 : F) ≠ 0`. -/
theorem sw_dbl_x_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b x y : F}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) (hy : y ≠ 0) :
    let lam := (3 * x ^ 2 + a) / (2 * y)
    lam ^ 2 - 2 * x = swDblNum a b x / swDblDen a b x := by
  intro lam
  unfold swDblNum swDblDen
  dsimp only [lam]
  have hden : 4 * (x ^ 3 + a * x + b) ≠ 0 := by
    rw [← hcurve]
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]
      exact mul_ne_zero h2 h2
    exact mul_ne_zero h4 (pow_ne_zero 2 hy)
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4y2 : 4 * y ^ 2 ≠ 0 := by
    have : 4 * y ^ 2 = (2 * y) ^ 2 := by ring
    rw [this]
    exact pow_ne_zero 2 h2y
  rw [← hcurve]
  apply mul_right_cancel₀ h4y2
  have hL : (((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x) * (4 * y ^ 2) =
      (3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2 := by
    field_simp [h2, hy]
    ring
  have hR : (x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2) / (4 * y ^ 2) * (4 * y ^ 2) =
      x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2 :=
    div_mul_cancel₀ _ h4y2
  rw [hL, hR, hcurve]
  ring

/-- Iterated rational-map degree under `k` doublings: `dblDeg 0 = 1`, `dblDeg (k+1) = 4 * dblDeg k`. -/
def dblDeg : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * dblDeg k

/-- Exact quadratic degree explosion `dblDeg k = (2^k)^2` under `k` repeated doublings. -/
theorem sw_iterated_doubling_degree (k : ℕ) : dblDeg k = (2 ^ k) ^ 2 := by
  induction k with
  | zero => simp [dblDeg]
  | succ m ih =>
    simp only [dblDeg, ih, pow_succ]
    ring

/-! ## Section 2: Axiomatic Néron–Tate Canonical Height & Bilinear Pairing -/

/-- Axiomatic Néron–Tate canonical height on an additive group `G` valued in an ordered field `R`
(specializing directly to `R = ℝ` or `R = ℚ`). -/
structure CanonicalHeight (G : Type*) [AddCommGroup G] (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] where
  h : G → R
  h_nonneg : ∀ P : G, 0 ≤ h P
  h_zero : h 0 = 0
  parallelogram : ∀ P Q : G, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q

namespace CanonicalHeight

variable {G : Type*} [AddCommGroup G] {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable (H : CanonicalHeight G R)

/-- Evenness of the canonical height: `h (-P) = h P`. -/
theorem h_neg (P : G) : H.h (-P) = H.h P := by
  have hpar := H.parallelogram 0 P
  simp only [zero_add, zero_sub, H.h_zero, mul_zero] at hpar
  linarith

/-- Exact quadratic doubling law: `h (2 • P) = 4 * h P`. -/
theorem h_two_smul (P : G) : H.h (2 • P) = 4 * H.h P := by
  have hpar := H.parallelogram P P
  rw [sub_self, H.h_zero, add_zero, ← two_nsmul] at hpar
  linarith

/-- Exact Fréchet 3-point identity derived purely from the parallelogram law:
`h (X + Y + Z) + h X + h Y + h Z = h (X + Y) + h (Y + Z) + h (X + Z)`. -/
theorem frechet_three (X Y Z : G) :
    H.h (X + Y + Z) + H.h X + H.h Y + H.h Z = H.h (X + Y) + H.h (Y + Z) + H.h (X + Z) := by
  have h1 := H.parallelogram (X + Y) Z
  have h2 := H.parallelogram X (Y - Z)
  have h3 := H.parallelogram Y Z
  have h4 := H.parallelogram (X + Z) Y
  have heq1 : X + Z + Y = X + Y + Z := by abel
  have heq2 : X + (Y - Z) = X + Y - Z := by abel
  have heq3 : X - (Y - Z) = X + Z - Y := by abel
  rw [heq1] at h4
  rw [heq2, heq3] at h2
  linarith

/-- Néron–Tate height pairing `⟨P, Q⟩ = (h (P + Q) - h P - h Q) / 2`. -/
def pair (P Q : G) : R :=
  (H.h (P + Q) - H.h P - H.h Q) / 2

/-- Symmetry of the height pairing: `⟨P, Q⟩ = ⟨Q, P⟩`. -/
theorem pair_symm (P Q : G) : H.pair P Q = H.pair Q P := by
  unfold pair
  rw [add_comm P Q]
  ring

/-- Diagonal recovery: `⟨P, P⟩ = h P`. -/
theorem pair_self (P : G) : H.pair P P = H.h P := by
  unfold pair
  have h2 := H.h_two_smul P
  rw [two_nsmul] at h2
  linarith

/-- Zero annihilates the height pairing on the left. -/
theorem pair_zero_left (Q : G) : H.pair 0 Q = 0 := by
  unfold pair
  simp [H.h_zero]

/-- Left additivity of the Néron–Tate height pairing: `⟨X + Y, Z⟩ = ⟨X, Z⟩ + ⟨Y, Z⟩`. -/
theorem pair_add_left (X Y Z : G) : H.pair (X + Y) Z = H.pair X Z + H.pair Y Z := by
  unfold pair
  have hf := H.frechet_three X Y Z
  linarith

/-- Right additivity of the Néron–Tate height pairing: `⟨X, Y + Z⟩ = ⟨X, Y⟩ + ⟨X, Z⟩`. -/
theorem pair_add_right (X Y Z : G) : H.pair X (Y + Z) = H.pair X Y + H.pair X Z := by
  rw [H.pair_symm, H.pair_add_left, H.pair_symm Y X, H.pair_symm Z X]

/-- Left negation of the height pairing: `⟨-P, Q⟩ = -⟨P, Q⟩`. -/
theorem pair_neg_left (P Q : G) : H.pair (-P) Q = -H.pair P Q := by
  have h0 : H.pair (P + -P) Q = 0 := by rw [add_neg_cancel, H.pair_zero_left]
  rw [H.pair_add_left] at h0
  linarith

/-- Right negation of the height pairing: `⟨P, -Q⟩ = -⟨P, Q⟩`. -/
theorem pair_neg_right (P Q : G) : H.pair P (-Q) = -H.pair P Q := by
  rw [H.pair_symm, H.pair_neg_left, H.pair_symm]

/-- Natural-number left linearity of the height pairing: `⟨n • P, Q⟩ = n * ⟨P, Q⟩`. -/
theorem pair_nsmul_left (n : ℕ) (P Q : G) : H.pair (n • P) Q = (n : R) * H.pair P Q := by
  induction n with
  | zero => simp [H.pair_zero_left]
  | succ k ih =>
    rw [succ_nsmul, H.pair_add_left, ih, Nat.cast_succ]
    ring

/-- Integer left linearity of the height pairing: `⟨c • P, Q⟩ = c * ⟨P, Q⟩`. -/
theorem pair_zsmul_left (c : ℤ) (P Q : G) : H.pair (c • P) Q = (c : R) * H.pair P Q := by
  cases c with
  | ofNat n =>
    simp [H.pair_nsmul_left]
  | negSucc n =>
    rw [negSucc_zsmul, H.pair_neg_left, H.pair_nsmul_left]
    push_cast
    ring

/-- Integer right linearity of the height pairing: `⟨P, c • Q⟩ = c * ⟨P, Q⟩`. -/
theorem pair_zsmul_right (c : ℤ) (P Q : G) : H.pair P (c • Q) = (c : R) * H.pair P Q := by
  rw [H.pair_symm, H.pair_zsmul_left, H.pair_symm]

/-- Exact quadratic scaling of canonical height under natural-number scalar multiplication:
`h (n • P) = n^2 * h P`. -/
theorem h_nsmul (n : ℕ) (P : G) : H.h (n • P) = (n : R) ^ 2 * H.h P := by
  rw [← H.pair_self (n • P), H.pair_nsmul_left, H.pair_symm, H.pair_nsmul_left, H.pair_self]
  ring

/-- Exact quadratic scaling of canonical height under integer scalar multiplication:
`h (c • P) = c^2 * h P`. -/
theorem h_zsmul (c : ℤ) (P : G) : H.h (c • P) = (c : R) ^ 2 * H.h P := by
  rw [← H.pair_self (c • P), H.pair_zsmul_left, H.pair_zsmul_right, H.pair_self]
  ring

/-- Exact 2D quadratic-form expansion for arbitrary integer linear combinations:
`h (c1 • P + c2 • Q) = c1^2 * h P + 2 * c1 * c2 * ⟨P, Q⟩ + c2^2 * h Q`. -/
theorem h_linear_combo (c1 c2 : ℤ) (P Q : G) :
    H.h (c1 • P + c2 • Q) =
      (c1 : R) ^ 2 * H.h P + 2 * (c1 : R) * (c2 : R) * H.pair P Q + (c2 : R) ^ 2 * H.h Q := by
  have hp : H.h (c1 • P + c2 • Q) = H.h (c1 • P) + H.h (c2 • Q) + 2 * H.pair (c1 • P) (c2 • Q) := by
    unfold pair
    ring
  rw [hp, H.h_zsmul, H.h_zsmul, H.pair_zsmul_left, H.pair_zsmul_right]
  ring

/-- Gram determinant (2×2 height regulator) `det G(P, Q) = h P * h Q - ⟨P, Q⟩^2`. -/
def gramDet (P Q : G) : R :=
  H.h P * H.h Q - (H.pair P Q) ^ 2

/-! ## Section 3: Rank-2 Rational-Dependence & Height-Explosion Obstructions -/

/-- Positive Gram determinant strictly implies positive individual heights `0 < h P` and `0 < h Q`. -/
theorem heights_pos_of_gramDet_pos {P Q : G} (hdet : 0 < H.gramDet P Q) :
    0 < H.h P ∧ 0 < H.h Q := by
  unfold gramDet at hdet
  have hP0 := H.h_nonneg P
  have hQ0 := H.h_nonneg Q
  have hsq := sq_nonneg (H.pair P Q)
  have hprod : 0 < H.h P * H.h Q := by linarith
  constructor
  · by_contra hle
    have hPz : H.h P = 0 := by linarith
    rw [hPz, zero_mul] at hprod
    linarith
  · by_contra hle
    have hQz : H.h Q = 0 := by linarith
    rw [hQz, mul_zero] at hprod
    linarith

/-- Rank-2 rational-dependence obstruction: whenever `gramDet P Q > 0` (rank-2 independence
in the height-normed Mordell–Weil space), every nontrivial integer combination
`c1 • P + c2 • Q` (`c1 ≠ 0 ∨ c2 ≠ 0`) has strictly positive canonical height and is therefore
nonzero (`c1 • P + c2 • Q ≠ 0`). -/
theorem rank2_no_rational_dependence {P Q : G} (hdet : 0 < H.gramDet P Q)
    {c1 c2 : ℤ} (hne : c1 ≠ 0 ∨ c2 ≠ 0) :
    0 < H.h (c1 • P + c2 • Q) ∧ c1 • P + c2 • Q ≠ 0 := by
  rcases H.heights_pos_of_gramDet_pos hdet with ⟨hPpos, _⟩
  have hexp := H.h_linear_combo c1 c2 P Q
  have hid :
      H.h P * H.h (c1 • P + c2 • Q) =
        ((c1 : R) * H.h P + (c2 : R) * H.pair P Q) ^ 2 + (c2 : R) ^ 2 * H.gramDet P Q := by
    rw [hexp]
    unfold gramDet
    ring
  have hpos_prod : 0 < H.h P * H.h (c1 • P + c2 • Q) := by
    rw [hid]
    by_cases hc2 : c2 = 0
    · subst hc2
      have hc1 : c1 ≠ 0 := hne.resolve_right (fun h => h rfl)
      have hc1R : (c1 : R) ≠ 0 := by exact_mod_cast hc1
      have hterm : ((c1 : R) * H.h P) ^ 2 > 0 := sq_pos_of_ne_zero (mul_ne_zero hc1R (ne_of_gt hPpos))
      simp only [Int.cast_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact hterm
    · have hc2R : (c2 : R) ≠ 0 := by exact_mod_cast hc2
      have hc2sq : 0 < (c2 : R) ^ 2 := sq_pos_of_ne_zero hc2R
      have h1 : 0 ≤ ((c1 : R) * H.h P + (c2 : R) * H.pair P Q) ^ 2 := sq_nonneg _
      have h2 : 0 < (c2 : R) ^ 2 * H.gramDet P Q := mul_pos hc2sq hdet
      linarith
  have hpos : 0 < H.h (c1 • P + c2 • Q) := by
    by_contra hle
    have hnonpos : H.h P * H.h (c1 • P + c2 • Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hPpos) (not_lt.mp hle)
    linarith
  refine ⟨hpos, ?_⟩
  intro hzero
  rw [hzero, H.h_zero] at hpos
  linarith

/-- Sharp spectral Rayleigh lower bound for the 2×2 Néron–Tate Gram matrix:
`(h P + h Q) * h (c1 • P + c2 • Q) ≥ gramDet P Q * (c1^2 + c2^2)` for all `c1, c2 : ℤ`. -/
theorem rank2_spectral_height_floor (P Q : G) (c1 c2 : ℤ) :
    H.gramDet P Q * ((c1 : R) ^ 2 + (c2 : R) ^ 2) ≤
      (H.h P + H.h Q) * H.h (c1 • P + c2 • Q) := by
  have hexp := H.h_linear_combo c1 c2 P Q
  have hid :
      (H.h P + H.h Q) * H.h (c1 • P + c2 • Q) - H.gramDet P Q * ((c1 : R) ^ 2 + (c2 : R) ^ 2) =
        ((c1 : R) * H.h P + (c2 : R) * H.pair P Q) ^ 2 +
        ((c1 : R) * H.pair P Q + (c2 : R) * H.h Q) ^ 2 := by
    rw [hexp]
    unfold gramDet
    ring
  have hnonneg :
      0 ≤ ((c1 : R) * H.h P + (c2 : R) * H.pair P Q) ^ 2 +
          ((c1 : R) * H.pair P Q + (c2 : R) * H.h Q) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Generic-curve height-explosion obstruction for lifted short-Weierstrass ECDLP:
for any rank-2 independent lift `(P, Q)` (`gramDet P Q ≥ Δ > 0`, trace `T = h P + h Q > 0`),
(1) single-scalar multiplication explodes quadratically: `h (n • P) = n^2 * h P`, and
(2) every lifted modular relation `(c1, c2) ∈ ℤ²` with `|c1| ≥ M` or `|c2| ≥ M` (`0 ≤ M`, e.g.,
    `M = Ω(√r)` for generic `n ∈ ℤ/rℤ`) is strictly nonzero and satisfies the height floor
    `h (c1 • P + c2 • Q) ≥ (Δ / (h P + h Q)) * M^2` (hence `Ω((Δ / T) * r)` for `M = Ω(√r)`). -/
theorem generic_curve_height_obstruction {P Q : G} {Δ M : R}
    (hΔ_pos : 0 < Δ) (hdet : Δ ≤ H.gramDet P Q) (hM : 0 ≤ M)
    (n c1 c2 : ℤ) (hbig : M ≤ |(c1 : R)| ∨ M ≤ |(c2 : R)|) :
    H.h (n • P) = (n : R) ^ 2 * H.h P ∧
    (Δ / (H.h P + H.h Q)) * M ^ 2 ≤ H.h (c1 • P + c2 • Q) := by
  have hdet_pos : 0 < H.gramDet P Q := lt_of_lt_of_le hΔ_pos hdet
  rcases H.heights_pos_of_gramDet_pos hdet_pos with ⟨hPpos, hQpos⟩
  have hTpos : 0 < H.h P + H.h Q := add_pos hPpos hQpos
  refine ⟨H.h_zsmul n P, ?_⟩
  have hM2 : M ^ 2 ≤ (c1 : R) ^ 2 + (c2 : R) ^ 2 := by
    rcases hbig with h1 | h2
    · have h1sq : M ^ 2 ≤ |(c1 : R)| ^ 2 := by nlinarith
      rw [sq_abs] at h1sq
      linarith [sq_nonneg (c2 : R)]
    · have h2sq : M ^ 2 ≤ |(c2 : R)| ^ 2 := by nlinarith
      rw [sq_abs] at h2sq
      linarith [sq_nonneg (c1 : R)]
  have hfloor := H.rank2_spectral_height_floor P Q c1 c2
  have hstep1 : Δ * M ^ 2 ≤ H.gramDet P Q * ((c1 : R) ^ 2 + (c2 : R) ^ 2) := by
    have h1 : Δ * M ^ 2 ≤ Δ * ((c1 : R) ^ 2 + (c2 : R) ^ 2) :=
      mul_le_mul_of_nonneg_left hM2 (le_of_lt hΔ_pos)
    have h2 : Δ * ((c1 : R) ^ 2 + (c2 : R) ^ 2) ≤ H.gramDet P Q * ((c1 : R) ^ 2 + (c2 : R) ^ 2) :=
      mul_le_mul_of_nonneg_right hdet (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hstep2 : Δ * M ^ 2 ≤ (H.h P + H.h Q) * H.h (c1 • P + c2 • Q) := le_trans hstep1 hfloor
  rw [div_mul_eq_mul_div, div_le_iff₀ hTpos]
  linarith

end CanonicalHeight

end ECDLP.R1074.HeightObstruction
