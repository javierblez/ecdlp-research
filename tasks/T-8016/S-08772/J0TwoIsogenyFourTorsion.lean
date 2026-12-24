import Mathlib

/-!
# T-8016: `j = 0` 2-Torsion Dichotomy, Exact Vélu 2-Isogeny (`j = 54000`),
# and `p ≡ 7 (mod 12)` Obstruction to Cyclic `ℤ/4ℤ` Subgroups

Formalizes the exact 2-power cofactor and 2-isogeny geometry of `j = 0` curves
`E_b : y^2 = x^3 + b`:
1. `j0_two_torsion_three_roots`: Whenever `ω^2 + ω + 1 = 0` (primitive cube root
   of unity, as in `𝔽_p` for `p ≡ 1 (mod 3)`) and `x0^3 + b = 0` with `x0 ≠ 0`,
   the polynomial `x^3 + b` splits completely into 3 distinct roots
   `{x0, ω*x0, ω^2*x0}` (so `2 ∣ #E_b(𝔽_p)` forces full `E_b(𝔽_p)[2] ≅ (ℤ/2ℤ)^2`).
2. `j0_velu_two_isogeny_curve_eq`: Given a 2-torsion point `T = (x0, 0)` on
   `E_b : y^2 = x^3 + b` (`x0^3 = -b`), the Vélu 2-isogeny
   `φ₂(x, y) = (x + 2*x0 + 3*x0^2/(x - x0), y*(1 - 3*x0^2/(x - x0)^2))`
   maps every affine point `(x, y)` (`x ≠ x0`) onto
   `E' : Y^2 = X^3 - 6*x0*X^2 - 3*x0^2*X`.
3. `j0_velu_two_isogeny_j_invariant`: The 2-isogenous curve `E'` defined as a
   Mathlib `WeierstrassCurve F` has `Δ(E') = 6912 * x0^6` and `c₄(E')^3 = 54000 * Δ(E')`
   (classical CM `j`-invariant `j = 54000 = 2 * 30^3`, discriminant `-12`).
4. `j0_p7_mod12_no_order4_roots`: Via `P₄(b, x) = (x^3 + 10*b)^2 - 3*(6*b)^2`
   and quadratic reciprocity for `3`, proves `P₄(b, x) ≠ 0` for all `b ≠ 0, x`
   whenever `p % 12 = 7` — so `4 ∣ #E_b(𝔽_p)` on `p ≡ 7 (mod 12)` always arises
   from `(ℤ/2ℤ)^2`, never from a cyclic `ℤ/4ℤ` subgroup.
-/

namespace J0TwoIsogenyFourTorsion

section TwoTorsionAndIsogeny

variable {F : Type*} [Field F]

/-- When `ω^2 + ω + 1 = 0` and `x0^3 = -b`, `x^3 + b` factors completely as
`(x - x0) * (x - ω * x0) * (x - ω^2 * x0)`, and all three roots are distinct
whenever `x0 ≠ 0` and `ω ≠ 1`. -/
theorem j0_two_torsion_three_roots (b x0 ω x : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx0 : x0 ^ 3 + b = 0) :
    x ^ 3 + b = (x - x0) * (x - ω * x0) * (x - ω ^ 2 * x0) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  linear_combination hx0 + x ^ 2 * x0 * hω - x * x0 ^ 2 * ω * hω + x0 ^ 3 * hω3

/-- Pairwise distinctness of the three 2-torsion x-coordinates `{x0, ω*x0, ω^2*x0}`
when `x0 ≠ 0`, `ω^2 + ω + 1 = 0`, and `ω ≠ 1`. -/
theorem j0_two_torsion_roots_distinct (x0 ω : F)
    (hx0 : x0 ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) (hω1 : ω ≠ 1) :
    x0 ≠ ω * x0 ∧ x0 ≠ ω ^ 2 * x0 ∧ ω * x0 ≠ ω ^ 2 * x0 := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0] at hω
    norm_num at hω
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h2
    have hsum : ω + 2 = 0 := by linear_combination hω - h2
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have h1 : ω = 1 := by linear_combination hω3 - ω * h2
    exact hω1 h1
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have : (ω - 1) * x0 = 0 := by linear_combination -heq
    exact hω1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx0))
  · intro heq
    have : (ω ^ 2 - 1) * x0 = 0 := by linear_combination -heq
    exact hω2_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx0))
  · intro heq
    have : ω * (ω - 1) * x0 = 0 := by linear_combination -heq
    have hmul := (mul_eq_zero.mp this).resolve_right hx0
    exact hω1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hω0))

/-- **Exact Vélu 2-isogeny from `E_b : y^2 = x^3 + b`** with kernel `T = (x0, 0)`
(`x0^3 + b = 0`) onto `E' : Y^2 = X^3 - 6*x0*X^2 - 3*x0^2*X`. -/
theorem j0_velu_two_isogeny_curve_eq (b x0 x y : F)
    (hx0 : x0 ^ 3 + b = 0) (hcurve : y ^ 2 = x ^ 3 + b) (hne : x - x0 ≠ 0) :
    let u := x - x0
    let X := u + 3 * x0 + 3 * x0 ^ 2 / u
    let Y := y * (1 - 3 * x0 ^ 2 / u ^ 2)
    Y ^ 2 = X ^ 3 - 6 * x0 * X ^ 2 - 3 * x0 ^ 2 * X := by
  dsimp only
  generalize hu : x - x0 = u at hne ⊢
  have hx : x = u + x0 := by linear_combination hu
  have hy2 : y ^ 2 = u ^ 3 + 3 * x0 * u ^ 2 + 3 * x0 ^ 2 * u := by
    rw [hcurve, hx]
    linear_combination hx0
  field_simp [hne]
  linear_combination (u ^ 2 - 3 * x0 ^ 2) ^ 2 * hy2

/-- Mathlib `WeierstrassCurve` for the 2-isogenous curve `E' : Y^2 = X^3 - 6*x0*X^2 - 3*x0^2*X`. -/
def veluTwoIsogenousCurve (x0 : F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := -6 * x0
  a₃ := 0
  a₄ := -3 * x0 ^ 2
  a₆ := 0

/-- Exact discriminant and classical CM `j`-invariant identity `c₄^3 = 54000 * Δ`
for the 2-isogenous curve `E' = E_b / ⟨(x0, 0)⟩`. -/
theorem j0_velu_two_isogeny_invariants (x0 : F) :
    (veluTwoIsogenousCurve x0).Δ = 6912 * x0 ^ 6 ∧
    (veluTwoIsogenousCurve x0).c₄ = 720 * x0 ^ 2 ∧
    (veluTwoIsogenousCurve x0).c₄ ^ 3 = 54000 * (veluTwoIsogenousCurve x0).Δ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [veluTwoIsogenousCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
    ring

end TwoTorsionAndIsogeny

section FourTorsionObstruction

/-- For any prime `p` with `p % 12 = 7`, `P₄(b, x) = x^6 + 20*b*x^3 - 8*b^2`
has zero roots in `ZMod p` for every `b ≠ 0`, ruling out cyclic `ℤ/4ℤ` subgroups
in `E_b(𝔽_p)` across all 6 sextic twists. -/
theorem j0_p7_mod12_no_order4_roots (p : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (b x : ZMod p) (hb : b ≠ 0) :
    x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd
    omega
  have h6ne : (6 : ZMod p) ≠ 0 := by
    have h6 : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [h6]
    exact mul_ne_zero h2ne h3ne
  have h6b : 6 * b ≠ 0 := mul_ne_zero h6ne hb
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqr : legendreSym 3 (p : ℤ) * legendreSym p (3 : ℤ) = (-1) ^ (p / 2 * (3 / 2)) := by
    simpa using legendreSym.quadratic_reciprocity (p := p) (q := 3) hp2 (by decide) hp3
  have hmod3 : (p : ℤ) % 3 = 1 := by omega
  have hleg3p : legendreSym 3 (p : ℤ) = 1 := by
    rw [legendreSym.mod]
    simp [hmod3]
  have hodd : Odd (p / 2 * (3 / 2)) := ⟨3 * (p / 12) + 1, by omega⟩
  have hleg : legendreSym p (3 : ℤ) = -1 := by
    rw [hleg3p, hodd.neg_one_pow, one_mul] at hqr
    exact hqr
  have hnsq : ¬ IsSquare (3 : ZMod p) := by
    simpa using (legendreSym.eq_neg_one_iff p (a := (3 : ℤ))).mp hleg
  intro hroot
  apply hnsq
  refine ⟨(x ^ 3 + 10 * b) / (6 * b), ?_⟩
  have hcs : (x ^ 3 + 10 * b) ^ 2 = 3 * (6 * b) ^ 2 := by linear_combination hroot
  field_simp [h6ne, hb, h6b]
  linear_combination -hcs

end FourTorsionObstruction

end J0TwoIsogenyFourTorsion
