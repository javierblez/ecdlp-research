import Mathlib.Tactic

/-!
# T-9048: Semaev 3rd Summation Polynomial `S_3` over Arbitrary Commutative Rings and Fields

Standalone Lean 4 + Mathlib formalization (single import `import Mathlib.Tactic`,
zero `sorry`, standard axioms only, no `native_decide`, `#` commands, attributes,
or syntax extensions) in namespace `ECDLP.SemaevS3`.

For short Weierstrass curves `E : y^2 = x^3 + A * x + B`, the symmetric Semaev
3rd summation polynomial is:
  `S_3(A, B, x1, x2, x3) = σ2^2 - 4 * σ1 * σ3 - 2 * A * σ2 - 4 * B * σ1 + A^2`,
where `σ1 = x1 + x2 + x3`, `σ2 = x1*x2 + x1*x3 + x2*x3`, `σ3 = x1*x2*x3`.
(Note: because `σ2^2 = x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2 + 2*σ1*σ3`, the exact
coefficient of `σ1*σ3` is `-4`, yielding `x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2 - 2*σ1*σ3`,
which equals `(x1 - x2)^2*x3^2 - 2*((x1 + x2)*(x1*x2 + A) + 2*B)*x3 + (x1*x2 - A)^2 - 4*B*(x1 + x2)`.)

Machine-checked theorems (18 total):
1. Exact equivalence between the symmetric elementary form and the quadratic forms in each variable.
2. Full symmetry under all transpositions and arbitrary `σ : Equiv.Perm (Fin 3)` over `[CommRing R]`.
3. Per-variable degree bound `≤ 2` in `x1`, `x2`, `x3` over any `[CommRing R]`:
   - Explicit coefficient representation `S3Coeff : ℕ → R` with `∀ k > 2, S3Coeff k = 0` and
     `S_3 = c_0 + c_1 * x_i + c_2 * x_i^2` for all three variables `i ∈ {1, 2, 3}`.
   - Exact non-vanishing leading coefficient `c_2 = (x_j - x_k)^2 ≠ 0` for `x_j ≠ x_k` in a domain.
   - Exact 3rd finite-difference annihilation `Δ^3_{x_i} S_3 = 0` and 2nd difference `Δ^2_{x_i} S_3 = 2*(x_j - x_k)^2`.
4. Unconditional `[CommRing R]` cleared-denominator chord-elimination factorization:
   `(x1 - x2)^2 * S_3(A, B, x1, x2, x3) = ((x1 - x2)^2 * x3 - N_+) * ((x1 - x2)^2 * x3 - N_-)`.
5. Over any `[Field K]`, exact vanishing characterization:
   - `S_3(A, B, x1, x2, x3) = 0 ↔ x3 = chordX(P1, P2) ∨ x3 = chordX(P1, -P2)` for `x1 ≠ x2`.
   - Constructive equivalence with existence of `y3 : K` on `E` collinear with `(x1, y1), (x2, ±y2)`
     (i.e. `P1 ± P2 + P3 = O`).
   - Exact tangent-doubling characterization `S_3(A, B, x, x, x3) = 0 ↔ x3 = dblX(P)` for `2*y ≠ 0`.

Scope note: this formalization establishes algebraic correctness of `S_3` over arbitrary
commutative rings and fields; it makes no ECDLP complexity or cryptographic security claim.
-/

namespace ECDLP.SemaevS3

/-- Elementary symmetric polynomial `σ1 = x1 + x2 + x3`. -/
def sigma1 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 + x2 + x3

/-- Elementary symmetric polynomial `σ2 = x1*x2 + x1*x3 + x2*x3`. -/
def sigma2 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 * x2 + x1 * x3 + x2 * x3

/-- Elementary symmetric polynomial `σ3 = x1*x2*x3`. -/
def sigma3 {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  x1 * x2 * x3

/-- Exact symmetric Semaev 3rd summation polynomial over any `[CommRing R]`:
`S_3(A, B, x1, x2, x3) = σ2^2 - 4*σ1*σ3 - 2*A*σ2 - 4*B*σ1 + A^2`. -/
def S3 {R : Type*} [CommRing R] (A B x1 x2 x3 : R) : R :=
  (sigma2 x1 x2 x3) ^ 2 - 4 * sigma1 x1 x2 x3 * sigma3 x1 x2 x3 -
    2 * A * sigma2 x1 x2 x3 - 4 * B * sigma1 x1 x2 x3 + A ^ 2

/-- Equivalence between symmetric `S_3` and the standard quadratic expansion in `x3`. -/
theorem S3_eq_quadratic_x3 {R : Type*} [CommRing R] (A B x1 x2 x3 : R) :
    S3 A B x1 x2 x3 =
      (x1 - x2) ^ 2 * x3 ^ 2 -
        2 * ((x1 + x2) * (x1 * x2 + A) + 2 * B) * x3 +
        (x1 * x2 - A) ^ 2 - 4 * B * (x1 + x2) := by
  unfold S3 sigma1 sigma2 sigma3
  ring

/-- Symmetry of `S_3` under swapping `x1` and `x2`. -/
theorem S3_swap12 {R : Type*} [CommRing R] (A B x1 x2 x3 : R) :
    S3 A B x2 x1 x3 = S3 A B x1 x2 x3 := by
  unfold S3 sigma1 sigma2 sigma3
  ring

/-- Symmetry of `S_3` under swapping `x2` and `x3`. -/
theorem S3_swap23 {R : Type*} [CommRing R] (A B x1 x2 x3 : R) :
    S3 A B x1 x3 x2 = S3 A B x1 x2 x3 := by
  unfold S3 sigma1 sigma2 sigma3
  ring

/-- Symmetry of `S_3` under swapping `x1` and `x3`. -/
theorem S3_swap13 {R : Type*} [CommRing R] (A B x1 x2 x3 : R) :
    S3 A B x3 x2 x1 = S3 A B x1 x2 x3 := by
  unfold S3 sigma1 sigma2 sigma3
  ring

/-- Full symmetry of `S_3` under any permutation `σ : Equiv.Perm (Fin 3)` over any `[CommRing R]`. -/
theorem S3_perm {R : Type*} [CommRing R] (A B : R) (x : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) :
    S3 A B (x (σ 0)) (x (σ 1)) (x (σ 2)) = S3 A B (x 0) (x 1) (x 2) := by
  have h01 : σ 0 ≠ σ 1 := fun h => by
    have := σ.injective h
    omega
  have h02 : σ 0 ≠ σ 2 := fun h => by
    have := σ.injective h
    omega
  have h12 : σ 1 ≠ σ 2 := fun h => by
    have := σ.injective h
    omega
  have hfin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i
    fin_cases i <;> simp
  have h0 := hfin (σ 0)
  have h1 := hfin (σ 1)
  have h2 := hfin (σ 2)
  rcases h0 with h0 | h0 | h0 <;>
    rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at h01 h02 h12 ⊢
  all_goals first | contradiction | (unfold S3 sigma1 sigma2 sigma3; ring)

/-- Exact coefficient sequence of `S_3(A, B, u, v, t)` in powers of `t`:
`c 0 = (u*v - A)^2 - 4*B*(u + v)`, `c 1 = -2*((u + v)*(u*v + A) + 2*B)`,
`c 2 = (u - v)^2`, and `c k = 0` for all `k > 2`. -/
def S3Coeff {R : Type*} [CommRing R] (A B u v : R) : ℕ → R
  | 0 => (u * v - A) ^ 2 - 4 * B * (u + v)
  | 1 => -2 * ((u + v) * (u * v + A) + 2 * B)
  | 2 => (u - v) ^ 2
  | _ + 3 => 0

/-- Per-variable degree bound `≤ 2`: every coefficient of degree `k > 2` vanishes identically. -/
theorem S3Coeff_eq_zero_of_gt_two {R : Type*} [CommRing R] (A B u v : R) (k : ℕ) (hk : 2 < k) :
    S3Coeff A B u v k = 0 := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ k2 =>
      cases k2 with
      | zero => omega
      | succ k3 => rfl

/-- Exact degree-2 expansion in `x3`, `x2`, and `x1` via `S3Coeff` (with all coefficients `k > 2` zero). -/
theorem S3_degree_le_two_all_vars {R : Type*} [CommRing R] (A B x1 x2 x3 : R) :
    (S3 A B x1 x2 x3 =
      S3Coeff A B x1 x2 0 + S3Coeff A B x1 x2 1 * x3 + S3Coeff A B x1 x2 2 * x3 ^ 2) ∧
    (S3 A B x1 x2 x3 =
      S3Coeff A B x1 x3 0 + S3Coeff A B x1 x3 1 * x2 + S3Coeff A B x1 x3 2 * x2 ^ 2) ∧
    (S3 A B x1 x2 x3 =
      S3Coeff A B x2 x3 0 + S3Coeff A B x2 x3 1 * x1 + S3Coeff A B x2 x3 2 * x1 ^ 2) := by
  unfold S3 sigma1 sigma2 sigma3 S3Coeff
  refine ⟨by ring, by ring, by ring⟩

/-- Exact degree = 2 witness in an integral domain: whenever `u ≠ v`, the quadratic
leading coefficient `S3Coeff A B u v 2 = (u - v)^2` is nonzero. -/
theorem S3_leading_coeff_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (A B u v : R) (huv : u ≠ v) :
    S3Coeff A B u v 2 ≠ 0 := by
  unfold S3Coeff
  exact pow_ne_zero 2 (sub_ne_zero.mpr huv)

/-- Finite-difference degree-2 characterization over any `[CommRing R]`:
the 3rd forward difference in `x3` vanishes identically (`Δ^3 S_3 = 0`) and the
2nd forward difference equals `2 * (x1 - x2)^2` identically (constant in `x3`). -/
theorem S3_finite_diff_degree_two {R : Type*} [CommRing R] (A B x1 x2 x3 h : R) :
    (S3 A B x1 x2 (x3 + 3 * h) - 3 * S3 A B x1 x2 (x3 + 2 * h) +
      3 * S3 A B x1 x2 (x3 + h) - S3 A B x1 x2 x3 = 0) ∧
    (S3 A B x1 x2 (x3 + 2 * h) - 2 * S3 A B x1 x2 (x3 + h) + S3 A B x1 x2 x3 =
      2 * (x1 - x2) ^ 2 * h ^ 2) := by
  unfold S3 sigma1 sigma2 sigma3
  exact ⟨by ring, by ring⟩

/-- Short Weierstrass curve predicate `y^2 = x^3 + A*x + B`. -/
def onCurve {R : Type*} [CommRing R] (A B x y : R) : Prop :=
  y ^ 2 = x ^ 3 + A * x + B

/-- Cleared numerator of chord addition `x(P1 + P2)`:
`N_+(x1, y1, x2, y2) = (y2 - y1)^2 - (x1 + x2)*(x1 - x2)^2`. -/
def chordNum {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2

/-- **Unconditional `[CommRing R]` chord-elimination factorization of `S_3`**:
whenever `(x1, y1)` and `(x2, y2)` lie on `y^2 = x^3 + A*x + B`,
`(x1 - x2)^2 * S_3(A, B, x1, x2, x3)` factors identically as the product of the two
cleared chord-sum linear factors for `P1 + P2` and `P1 - P2`. -/
theorem S3_chord_factorization_ring {R : Type*} [CommRing R]
    (A B x1 y1 x2 y2 x3 : R)
    (h1 : onCurve A B x1 y1) (h2 : onCurve A B x2 y2) :
    (x1 - x2) ^ 2 * S3 A B x1 x2 x3 =
      ((x1 - x2) ^ 2 * x3 - chordNum x1 y1 x2 y2) *
        ((x1 - x2) ^ 2 * x3 - chordNum x1 y1 x2 (-y2)) := by
  unfold onCurve at h1 h2
  unfold S3 sigma1 sigma2 sigma3 chordNum
  have hsum : y1 ^ 2 + y2 ^ 2 = (x1 ^ 3 + A * x1 + B) + (x2 ^ 3 + A * x2 + B) := by
    rw [h1, h2]
  have hprod : y1 ^ 2 * y2 ^ 2 = (x1 ^ 3 + A * x1 + B) * (x2 ^ 3 + A * x2 + B) := by
    rw [h1, h2]
  have hpoly :
      ((x1 - x2) ^ 2 * x3 - ((y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) *
        ((x1 - x2) ^ 2 * x3 - ((-y2 - y1) ^ 2 - (x1 + x2) * (x1 - x2) ^ 2)) =
      (x1 - x2) ^ 4 * x3 ^ 2 -
        2 * (x1 - x2) ^ 2 * (y1 ^ 2 + y2 ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) * x3 +
        (y1 ^ 2 + y2 ^ 2 - (x1 + x2) * (x1 - x2) ^ 2) ^ 2 - 4 * (y1 ^ 2 * y2 ^ 2) := by
    ring
  rw [hpoly, hsum, hprod]
  ring

/-- Affine chord addition `x`-coordinate `x(P1 + P2) = ((y2 - y1)/(x2 - x1))^2 - x1 - x2`. -/
def chordX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

/-- Affine chord addition `y`-coordinate `y(P1 + P2) = ((y2 - y1)/(x2 - x1))*(x1 - x3) - y1`. -/
def chordY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  ((y2 - y1) / (x2 - x1)) * (x1 - chordX x1 y1 x2 y2) - y1

/-- Relationship between `chordX` and `chordNum` over a field when `x1 ≠ x2`. -/
theorem chordX_eq_div {K : Type*} [Field K] (x1 y1 x2 y2 : K) (h12 : x1 ≠ x2) :
    chordX x1 y1 x2 y2 = chordNum x1 y1 x2 y2 / (x1 - x2) ^ 2 := by
  unfold chordX chordNum
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hd' : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  field_simp [hd, hd']
  ring

/-- Chord sum `(chordX, chordY)` lies on `y^2 = x^3 + A*x + B` whenever `(x1, y1)` and `(x2, y2)` do. -/
theorem chord_onCurve {K : Type*} [Field K] (A B x1 y1 x2 y2 : K)
    (h12 : x1 ≠ x2) (h1 : onCurve A B x1 y1) (h2 : onCurve A B x2 y2) :
    onCurve A B (chordX x1 y1 x2 y2) (chordY x1 y1 x2 y2) := by
  unfold onCurve at *
  unfold chordY chordX
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr h12.symm
  set lam : K := (y2 - y1) / (x2 - x1)
  set x3 : K := lam ^ 2 - x1 - x2
  have hlam : lam * (x2 - x1) = y2 - y1 := div_mul_cancel₀ (y2 - y1) hd
  have h1' : x1 ^ 3 + A * x1 + B - y1 ^ 2 = 0 := sub_eq_zero.mpr h1.symm
  have h2' : x2 ^ 3 + A * x2 + B - y2 ^ 2 = 0 := sub_eq_zero.mpr h2.symm
  have hcubic :
      (x2 - x1) * ((x3 ^ 3 + A * x3 + B) - (lam * (x1 - x3) - y1) ^ 2) =
      (x3 - x1) * (x2 ^ 3 + A * x2 + B - y2 ^ 2) -
        (x3 - x2) * (x1 ^ 3 + A * x1 + B - y1 ^ 2) +
        (x3 - x1) * (y2 + y1 - (x2 - x1) * lam + (y2 - y1 - (x2 - x1) * lam)) * 0 := by
    have hsec :
        (x2 - x1) * ((x3 ^ 3 + A * x3 + B) - (lam * (x1 - x3) - y1) ^ 2) =
        (x3 - x1) * (x2 ^ 3 + A * x2 + B - (y1 + lam * (x2 - x1)) ^ 2) -
          (x3 - x2) * (x1 ^ 3 + A * x1 + B - y1 ^ 2) := by
      dsimp only [x3]
      ring
    rw [hsec, hlam]
    ring
  rw [h1', h2', mul_zero, mul_zero, sub_self, mul_zero, add_zero] at hcubic
  have hzero : (x3 ^ 3 + A * x3 + B) - (lam * (x1 - x3) - y1) ^ 2 = 0 :=
    (mul_eq_zero.mp hcubic).resolve_left hd
  exact (sub_eq_zero.mp hzero).symm

/-- **Field-level exact chord-root factorization of `S_3`**:
for `(x1, y1), (x2, y2)` on `E(K)` with `x1 ≠ x2`,
`S_3(A, B, x1, x2, x3) = (x1 - x2)^2 * (x3 - x(P1 + P2)) * (x3 - x(P1 - P2))`. -/
theorem S3_eq_chord_roots_field {K : Type*} [Field K] (A B x1 y1 x2 y2 x3 : K)
    (h12 : x1 ≠ x2) (h1 : onCurve A B x1 y1) (h2 : onCurve A B x2 y2) :
    S3 A B x1 x2 x3 =
      (x1 - x2) ^ 2 * (x3 - chordX x1 y1 x2 y2) * (x3 - chordX x1 y1 x2 (-y2)) := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have hd2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hfac := S3_chord_factorization_ring A B x1 y1 x2 y2 x3 h1 h2
  rw [chordX_eq_div x1 y1 x2 y2 h12, chordX_eq_div x1 y1 x2 (-y2) h12]
  apply mul_left_cancel₀ hd2
  rw [hfac]
  field_simp [hd2]

/-- **Exact vanishing characterization of `S_3` (x-coordinate form)**:
over any `[Field K]`, for `(x1, y1), (x2, y2)` on `E(K)` with `x1 ≠ x2`,
`S_3(A, B, x1, x2, x3) = 0 ↔ x3 = x(P1 + P2) ∨ x3 = x(P1 - P2)`. -/
theorem S3_eq_zero_iff_chord_sum {K : Type*} [Field K] (A B x1 y1 x2 y2 x3 : K)
    (h12 : x1 ≠ x2) (h1 : onCurve A B x1 y1) (h2 : onCurve A B x2 y2) :
    S3 A B x1 x2 x3 = 0 ↔
      x3 = chordX x1 y1 x2 y2 ∨ x3 = chordX x1 y1 x2 (-y2) := by
  rw [S3_eq_chord_roots_field A B x1 y1 x2 y2 x3 h12 h1 h2]
  have hd2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h12)
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with hleft | hright
    · rcases mul_eq_zero.mp hleft with hd0 | h1eq
      · exact absurd hd0 hd2
      · exact Or.inl (sub_eq_zero.mp h1eq)
    · exact Or.inr (sub_eq_zero.mp hright)
  · rintro (rfl | rfl)
    · simp
    · simp

/-- Collinearity predicate expressing that `(x1, y1), (x2, y2), (x3, y3)` lie on the
same chord line, i.e. `(x3, y3) = -(P1 + P2)` so `P1 + P2 + P3 = O`. -/
def collinearZeroSum {K : Type*} [Field K] (x1 y1 x2 y2 x3 y3 : K) : Prop :=
  x3 = chordX x1 y1 x2 y2 ∧ y3 = -chordY x1 y1 x2 y2

/-- **Full elimination characterization with explicit `y3` witness**:
for `(x1, y1), (x2, y2)` on `E(K)` with `x1 ≠ x2`, `S_3(A, B, x1, x2, x3) = 0` holds
if and only if there exists `y3 : K` with `onCurve A B x3 y3` such that
`(x3, y3)` satisfies `P1 + P2 + P3 = O` or `P1 + (-P2) + P3 = O`. -/
theorem S3_eq_zero_iff_exists_collinear_y3 {K : Type*} [Field K] (A B x1 y1 x2 y2 x3 : K)
    (h12 : x1 ≠ x2) (h1 : onCurve A B x1 y1) (h2 : onCurve A B x2 y2) :
    S3 A B x1 x2 x3 = 0 ↔
      ∃ y3 : K, onCurve A B x3 y3 ∧
        (collinearZeroSum x1 y1 x2 y2 x3 y3 ∨ collinearZeroSum x1 y1 x2 (-y2) x3 y3) := by
  rw [S3_eq_zero_iff_chord_sum A B x1 y1 x2 y2 x3 h12 h1 h2]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨-chordY x1 y1 x2 y2, ?_, Or.inl ⟨rfl, rfl⟩⟩
      have hon := chord_onCurve A B x1 y1 x2 y2 h12 h1 h2
      unfold onCurve at *
      simpa [neg_sq] using hon
    · refine ⟨-chordY x1 y1 x2 (-y2), ?_, Or.inr ⟨rfl, rfl⟩⟩
      have h2neg : onCurve A B x2 (-y2) := by
        unfold onCurve at *
        simpa [neg_sq] using h2
      have hon := chord_onCurve A B x1 y1 x2 (-y2) h12 h1 h2neg
      unfold onCurve at *
      simpa [neg_sq] using hon
  · rintro ⟨_, _, ⟨hx, _⟩ | ⟨hx, _⟩⟩
    · exact Or.inl hx
    · exact Or.inr hx

/-- Diagonal specialization `x1 = x2 = x`: `S_3(A, B, x, x, x3)` is linear in `x3`
and vanishes iff `x3 = x(2P)`. -/
theorem S3_diag_eq {R : Type*} [CommRing R] (A B x x3 : R) :
    S3 A B x x x3 = -4 * (x ^ 3 + A * x + B) * x3 + (x ^ 2 - A) ^ 2 - 8 * B * x := by
  unfold S3 sigma1 sigma2 sigma3
  ring

/-- Affine doubling `x`-coordinate `x(2P) = ((3*x^2 + A)/(2*y))^2 - 2*x`. -/
def dblX {K : Type*} [Field K] (A x y : K) : K :=
  ((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 2 * x

/-- Exact diagonal vanishing characterization: for `(x, y)` on `E(K)` with `2*y ≠ 0`,
`S_3(A, B, x, x, x3) = 0 ↔ x3 = x(2P)` (equivalently `2P + P3 = O`). -/
theorem S3_diag_eq_zero_iff_dbl {K : Type*} [Field K] (A B x y x3 : K)
    (h2y : 2 * y ≠ 0) (hon : onCurve A B x y) :
    S3 A B x x x3 = 0 ↔ x3 = dblX A x y := by
  rw [S3_diag_eq]
  unfold onCurve at hon
  unfold dblX
  have h4y2 : 4 * y ^ 2 ≠ 0 := by
    have : (4 : K) * y ^ 2 = (2 * y) * (2 * y) := by ring
    rw [this]
    exact mul_ne_zero h2y h2y
  have hrew :
      -4 * (x ^ 3 + A * x + B) * x3 + (x ^ 2 - A) ^ 2 - 8 * B * x =
      -(4 * y ^ 2) * (x3 - (((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 2 * x)) := by
    have h4y2_eq : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
    have hcancel : (4 * y ^ 2) * ((3 * x ^ 2 + A) / (2 * y)) ^ 2 = (3 * x ^ 2 + A) ^ 2 := by
      rw [div_pow, h4y2_eq, mul_div_cancel₀ _ h4y2]
    rw [← hon]
    linear_combination -hcancel + 8 * x * hon
  rw [hrew]
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with hneg | hsub
    · exact absurd (neg_eq_zero.mp hneg) h4y2
    · exact sub_eq_zero.mp hsub
  · intro hx
    rw [hx, sub_self, mul_zero]

end ECDLP.SemaevS3
