import Mathlib.Tactic

/-!
# T-9484: Semaev `S_3` Symmetry, Chord-Addition Soundness, Resultant Degree-Doubling, and Bézout Barrier

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.SemaevResultant`:
1. Exact polynomial definitions of `S2` and `S3` on general short-Weierstrass curves `y^2 = x^3 + a*x + b`
   over arbitrary `[CommRing R]`.
2. Exact full `S_3`-permutation symmetry (all 6 permutations of `(x1, x2, x3)`) and doubling specialization
   `S3 a b x x x3 = swDblNum a b x - swDblDen a b x * x3`, plus tangent-doubling soundness.
3. Exact chord-addition soundness over any `[Field F]`: `S3 a b x1 x2 x_plus = 0` and `S3 a b x1 x2 x_minus = 0`,
   together with the exact two-root factorization `S3 a b x1 x2 X = (x1 - x2)^2 * (X - x_plus) * (X - x_minus)`
   and root completeness `S3 a b x1 x2 X = 0 ↔ X = x_plus ∨ X = x_minus`.
4. Exact Sylvester resultant degree-doubling recurrence `semaevDeg m = 2 ^ (m - 2)` for `m ≥ 2`,
   total degree `m * 2 ^ (m - 2)`, and super-exponential Bézout bound
   `(semaevDeg m) ^ (m - 1) = 2 ^ ((m - 1) * (m - 2))`.
-/

namespace ECDLP.SemaevResultant

/-- Second Semaev summation polynomial `S_2(x_1, x_2) = x_1 - x_2`. -/
def S2 {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  x1 - x2

/-- Third Semaev summation polynomial `S_3(x_1, x_2, x_3)` for `y^2 = x^3 + a*x + b`. -/
def S3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

/-- Short-Weierstrass doubling x-coordinate numerator `x^4 - 2*a*x^2 - 8*b*x + a^2`. -/
def swDblNum {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

/-- Short-Weierstrass doubling x-coordinate denominator `4*(x^3 + a*x + b)`. -/
def swDblDen {R : Type*} [CommRing R] (a b x : R) : R :=
  4 * (x ^ 3 + a * x + b)

/-- Curve membership predicate for `E : y^2 = x^3 + a*x + b`. -/
def OnSW {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Affine chord-addition x-coordinate `x(P_1 + P_2)` for `x_1 ≠ x_2`. -/
def chordX {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

/-- Affine tangent-doubling x-coordinate `x([2]P)` for `y ≠ 0`. -/
def dblX {F : Type*} [Field F] (a x y : F) : F :=
  ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x

/-! ### Part 1: Full `S_3`-permutation symmetry and doubling specialization -/

theorem S2_antisymm {R : Type*} [CommRing R] (x1 x2 : R) :
    S2 x2 x1 = -S2 x1 x2 := by
  unfold S2
  ring

theorem S3_swap12 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x2 x1 x3 = S3 a b x1 x2 x3 := by
  unfold S3
  ring

theorem S3_swap23 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x1 x3 x2 = S3 a b x1 x2 x3 := by
  unfold S3
  ring

theorem S3_swap13 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x3 x2 x1 = S3 a b x1 x2 x3 := by
  unfold S3
  ring

theorem S3_cycle_left {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x2 x3 x1 = S3 a b x1 x2 x3 := by
  unfold S3
  ring

theorem S3_cycle_right {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x3 x1 x2 = S3 a b x1 x2 x3 := by
  unfold S3
  ring

/-- Unified 6-permutation symmetry theorem for `S_3(x_1, x_2, x_3)`. -/
theorem S3_full_symmetry {R : Type*} [CommRing R] (a b x1 x2 x3 : R) :
    S3 a b x2 x1 x3 = S3 a b x1 x2 x3 ∧
    S3 a b x1 x3 x2 = S3 a b x1 x2 x3 ∧
    S3 a b x3 x2 x1 = S3 a b x1 x2 x3 ∧
    S3 a b x2 x3 x1 = S3 a b x1 x2 x3 ∧
    S3 a b x3 x1 x2 = S3 a b x1 x2 x3 :=
  ⟨S3_swap12 a b x1 x2 x3, S3_swap23 a b x1 x2 x3, S3_swap13 a b x1 x2 x3,
   S3_cycle_left a b x1 x2 x3, S3_cycle_right a b x1 x2 x3⟩

/-- Exact doubling specialization: `S_3(x, x, x_3) = swDblNum(a, b, x) - swDblDen(a, b, x) * x_3`. -/
theorem S3_doubling_spec {R : Type*} [CommRing R] (a b x x3 : R) :
    S3 a b x x x3 = swDblNum a b x - swDblDen a b x * x3 := by
  unfold S3 swDblNum swDblDen
  ring

/-- Tangent-doubling soundness over any `[Field F]`: if `y^2 = x^3 + a*x + b`, `2 ≠ 0`, `y ≠ 0`,
then `S_3(x, x, dblX a x y) = 0`. -/
theorem S3_tangent_dbl_sound {F : Type*} [Field F] {a b x y : F}
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) (hcurve : OnSW a b x y) :
    S3 a b x x (dblX a x y) = 0 := by
  rw [S3_doubling_spec]
  unfold OnSW at hcurve
  unfold swDblNum swDblDen dblX
  have h2y : (2 : F) * y ≠ 0 := mul_ne_zero h2 hy
  field_simp [h2y]
  rw [hcurve]
  ring

/-! ### Part 2: Exact two-root factorization and chord-addition soundness -/

/-- Exact two-root factorization over any `[Field F]`: for `(x1, y1), (x2, y2)` on `E`
with `x1 ≠ x2`, `S_3(x1, x2, X) = (x1 - x2)^2 * (X - x(P1+P2)) * (X - x(P1-P2))`. -/
theorem S3_two_root_factor {F : Type*} [Field F] {a b x1 y1 x2 y2 : F}
    (h1 : OnSW a b x1 y1) (h2 : OnSW a b x2 y2) (hne : x1 ≠ x2) (X : F) :
    S3 a b x1 x2 X =
      (x1 - x2) ^ 2 * (X - chordX x1 y1 x2 y2) * (X - chordX x1 y1 x2 (-y2)) := by
  unfold OnSW at h1 h2
  unfold S3 chordX
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hdx]
  ring_nf
  have hy1_4 : y1 ^ 4 = (x1 ^ 3 + a * x1 + b) ^ 2 := by
    calc
      y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = (x1 ^ 3 + a * x1 + b) ^ 2 := by rw [h1]
  have hy2_4 : y2 ^ 4 = (x2 ^ 3 + a * x2 + b) ^ 2 := by
    calc
      y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
      _ = (x2 ^ 3 + a * x2 + b) ^ 2 := by rw [h2]
  rw [hy1_4, hy2_4, h1, h2]
  ring

/-- Chord-addition soundness for `P_1 + P_2`: `S_3(x_1, x_2, x(P_1 + P_2)) = 0`. -/
theorem S3_chord_add_sound {F : Type*} [Field F] {a b x1 y1 x2 y2 : F}
    (h1 : OnSW a b x1 y1) (h2 : OnSW a b x2 y2) (hne : x1 ≠ x2) :
    S3 a b x1 x2 (chordX x1 y1 x2 y2) = 0 := by
  rw [S3_two_root_factor h1 h2 hne]
  ring

/-- Chord-subtraction soundness for `P_1 - P_2`: `S_3(x_1, x_2, x(P_1 - P_2)) = 0`. -/
theorem S3_chord_sub_sound {F : Type*} [Field F] {a b x1 y1 x2 y2 : F}
    (h1 : OnSW a b x1 y1) (h2 : OnSW a b x2 y2) (hne : x1 ≠ x2) :
    S3 a b x1 x2 (chordX x1 y1 x2 (-y2)) = 0 := by
  rw [S3_two_root_factor h1 h2 hne]
  ring

/-- Exact converse completeness: for distinct `x_1 ≠ x_2` on `E`, `S_3(x_1, x_2, X) = 0`
if and only if `X = x(P_1 + P_2)` or `X = x(P_1 - P_2)`. -/
theorem S3_root_iff {F : Type*} [Field F] {a b x1 y1 x2 y2 : F}
    (h1 : OnSW a b x1 y1) (h2 : OnSW a b x2 y2) (hne : x1 ≠ x2) (X : F) :
    S3 a b x1 x2 X = 0 ↔ X = chordX x1 y1 x2 y2 ∨ X = chordX x1 y1 x2 (-y2) := by
  rw [S3_two_root_factor h1 h2 hne X]
  have hdx2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  constructor
  · intro hprod
    rcases mul_eq_zero.mp hprod with h12 | hm
    · rcases mul_eq_zero.mp h12 with hsq | hp
      · exact absurd hsq hdx2
      · left; exact sub_eq_zero.mp hp
    · right; exact sub_eq_zero.mp hm
  · rintro (rfl | rfl) <;> ring

/-! ### Part 3: Sylvester resultant degree-doubling law and Bézout barrier -/

/-- Sylvester resultant degree formula in an external variable `y`:
`deg_y(Res_X(f, g)) = deg_X(f) * deg_y(g) + deg_X(g) * deg_y(f)`. -/
def sylvesterResDeg (dx_f dy_f dx_g dy_g : ℕ) : ℕ :=
  dx_f * dy_g + dx_g * dy_f

/-- In `S_{m+1} = Res_X(S_m(x_1, ..., x_{m-1}, X), S_3(x_m, x_{m+1}, X))`, both old variables
`x_i` (`deg_y f = d, deg_y g = 0`) and new variables `x_m, x_{m+1}` (`deg_y f = 0, deg_y g = 2`)
yield the exact same doubled degree `2 * d`. -/
theorem semaev_res_deg_old_eq_new (d : ℕ) :
    sylvesterResDeg d d 2 0 = 2 * d ∧ sylvesterResDeg d 0 2 2 = 2 * d := by
  unfold sylvesterResDeg
  omega

/-- Per-variable degree `deg_{x_i}(S_m)` defined by the Sylvester resultant recursion
starting from `deg(S_2) = 1` and eliminating `X` with `S_3` (`deg_X(S_3) = 2`). -/
def semaevDeg : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => sylvesterResDeg (semaevDeg (n + 2)) (semaevDeg (n + 2)) 2 0

/-- Exact degree-doubling recurrence: `semaevDeg (m + 1) = 2 * semaevDeg m` for `m ≥ 2`. -/
theorem semaevDeg_succ {m : ℕ} (hm : 2 ≤ m) :
    semaevDeg (m + 1) = 2 * semaevDeg m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have heq : 2 + k + 1 = k + 3 := by omega
  have heq2 : 2 + k = k + 2 := by omega
  rw [heq, heq2]
  change sylvesterResDeg (semaevDeg (k + 2)) (semaevDeg (k + 2)) 2 0 = 2 * semaevDeg (k + 2)
  unfold sylvesterResDeg
  omega

/-- Closed-form per-variable degree law: `semaevDeg m = 2 ^ (m - 2)` for all `m ≥ 2`. -/
theorem semaevDeg_eq_pow {m : ℕ} (hm : 2 ≤ m) :
    semaevDeg m = 2 ^ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero =>
    rfl
  | succ j ih =>
    have hstep : 2 + (j + 1) = (2 + j) + 1 := by omega
    rw [hstep, semaevDeg_succ (by omega), ih]
    have hsub1 : 2 + j - 2 = j := by omega
    have hsub2 : 2 + j + 1 - 2 = j + 1 := by omega
    rw [hsub1, hsub2, pow_succ']

/-- Total-degree upper bound `m * deg_{x_i}(S_m) = m * 2 ^ (m - 2)` for `m ≥ 2`. -/
def semaevTotalDeg (m : ℕ) : ℕ :=
  m * semaevDeg m

theorem semaevTotalDeg_eq {m : ℕ} (hm : 2 ≤ m) :
    semaevTotalDeg m = m * 2 ^ (m - 2) := by
  unfold semaevTotalDeg
  rw [semaevDeg_eq_pow hm]

/-- Bézout product bound for an `(m - 1)`-equation Semaev polynomial system of degree `semaevDeg m`. -/
def bezoutBound (m : ℕ) : ℕ :=
  (semaevDeg m) ^ (m - 1)

/-- Super-exponential Bézout degree explosion:
`(semaevDeg m) ^ (m - 1) = 2 ^ ((m - 1) * (m - 2))` for all `m ≥ 2`. -/
theorem bezoutBound_eq_pow {m : ℕ} (hm : 2 ≤ m) :
    bezoutBound m = 2 ^ ((m - 1) * (m - 2)) := by
  unfold bezoutBound
  rw [semaevDeg_eq_pow hm, ← pow_mul, mul_comm]

/-- Step amplification of the Bézout barrier: incrementing `m` multiplies the Bézout bound
by `2 ^ (2 * (m - 1))`. -/
theorem bezoutBound_step {m : ℕ} (hm : 2 ≤ m) :
    bezoutBound (m + 1) = 2 ^ (2 * (m - 1)) * bezoutBound m := by
  rw [bezoutBound_eq_pow (by omega), bezoutBound_eq_pow hm, ← pow_add]
  congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have s1 : 2 + k + 1 - 1 = k + 2 := by omega
  have s2 : 2 + k + 1 - 2 = k + 1 := by omega
  have s3 : 2 + k - 1 = k + 1 := by omega
  have s4 : 2 + k - 2 = k := by omega
  rw [s1, s2, s3, s4]
  ring

/-- Concrete milestone values of Semaev per-variable degree and Bézout bound for `m = 2, 3, 4, 5`. -/
theorem semaev_concrete_values :
    semaevDeg 2 = 1 ∧ semaevDeg 3 = 2 ∧ semaevDeg 4 = 4 ∧ semaevDeg 5 = 8 ∧
    bezoutBound 2 = 1 ∧ bezoutBound 3 = 4 ∧ bezoutBound 4 = 64 ∧ bezoutBound 5 = 4096 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end ECDLP.SemaevResultant
