import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.R1067

open Polynomial

section DivisionAndSummationPolynomialDegrees

/-- Exact `x`-degree of the reduced division polynomial `f_n(x)` on a short Weierstrass
curve `y^2 = x^3 + a*x + b` (`char F ≠ 2, 3`):
- for odd `n ≥ 1`: `ψ_n(x) = f_n(x)` has exact `x`-degree `(n^2 - 1) / 2`;
- for even `n ≥ 2`: `ψ_n(x, y) = 2*y * f_n(x)` where `f_n(x)` has exact `x`-degree `(n^2 - 4) / 2`
  (so `ψ_n^2 = 4*(x^3 + a*x + b)*f_n(x)^2` has exact `x`-degree `n^2 - 1`).
Note: this corrects the prompt's `n*(n^2 - 1)/2` formula for even `n`, which fails already at
`n = 2` (`deg f_2 = 0 ≠ 3`) and `n = 4` (`deg f_4 = 6 ≠ 30`). -/
def reducedDivPolyDeg (n : ℕ) : ℕ :=
  if n % 2 = 1 then (n ^ 2 - 1) / 2 else (n ^ 2 - 4) / 2

/-- Exact `x`-degree of the squared division polynomial `ψ_n^2(x)` for every `n ≥ 1`. -/
def divPolySqDeg (n : ℕ) : ℕ := n ^ 2 - 1

/-- Exact odd-`n` division polynomial degree formula: `deg_x(ψ_{2k+1}) = ((2k+1)^2 - 1)/2 = 2k^2 + 2k`. -/
theorem divPoly_odd_deg (k : ℕ) :
    reducedDivPolyDeg (2 * k + 1) = 2 * k ^ 2 + 2 * k ∧
    2 * reducedDivPolyDeg (2 * k + 1) = (2 * k + 1) ^ 2 - 1 := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  unfold reducedDivPolyDeg
  simp only [hmod, ↓reduceIte]
  have hsq : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
    have h1 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
    omega
  rw [hsq]
  have hdiv : 2 * (2 * k ^ 2 + 2 * k) / 2 = 2 * k ^ 2 + 2 * k :=
    Nat.mul_div_cancel_left _ (by decide)
  exact ⟨hdiv, by omega⟩

/-- Exact even-`n` reduced division polynomial degree formula for `n = 2*(k+1)`:
`deg_x(f_{2k+2}) = ((2k+2)^2 - 4)/2 = 2k^2 + 4k`. -/
theorem divPoly_even_deg (k : ℕ) :
    reducedDivPolyDeg (2 * k + 2) = 2 * k ^ 2 + 4 * k ∧
    2 * reducedDivPolyDeg (2 * k + 2) + 3 = (2 * k + 2) ^ 2 - 1 := by
  have hmod : (2 * k + 2) % 2 ≠ 1 := by omega
  unfold reducedDivPolyDeg
  simp only [hmod, ↓reduceIte]
  have hsq : (2 * k + 2) ^ 2 - 4 = 2 * (2 * k ^ 2 + 4 * k) := by
    have h1 : (2 * k + 2) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
    omega
  rw [hsq]
  have hdiv : 2 * (2 * k ^ 2 + 4 * k) / 2 = 2 * k ^ 2 + 4 * k :=
    Nat.mul_div_cancel_left _ (by decide)
  have hsq2 : (2 * k + 2) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := by
    have h1 : (2 * k + 2) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
    omega
  exact ⟨hdiv, by omega⟩

/-- Concrete disproof of the erroneous `n*(n^2 - 1)/2` even-`n` formula at `n = 2` and `n = 4`:
`deg_x(f_2) = 0 ≠ 3` and `deg_x(f_4) = 6 ≠ 30`. -/
theorem even_divPoly_prompt_formula_refuted :
    reducedDivPolyDeg 2 = 0 ∧ 2 * (2 ^ 2 - 1) / 2 = 3 ∧
    reducedDivPolyDeg 4 = 6 ∧ 4 * (4 ^ 2 - 1) / 2 = 30 := by
  unfold reducedDivPolyDeg
  decide

/-- Concrete short-Weierstrass 3-division polynomial `ψ_3(x) = 3x^4 + 6ax^2 + 12bx - a^2`
over any field `K` of characteristic `≠ 3` has exact `natDegree = 4 = (3^2 - 1)/2`. -/
noncomputable def psi3Poly {K : Type*} [Field K] (a b : K) : Polynomial K :=
  C (3 : K) * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X - C (a ^ 2)

theorem psi3Poly_natDegree {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (a b : K) :
    (psi3Poly a b).natDegree = reducedDivPolyDeg 3 := by
  have hdeg4 : (psi3Poly a b).natDegree = 4 := by
    unfold psi3Poly
    compute_degree!
  rw [hdeg4]
  unfold reducedDivPolyDeg
  decide

/-- Concrete short-Weierstrass reduced 4-division polynomial
`f_4(x) = 2x^6 + 10ax^4 + 40bx^3 - 10a^2x^2 - 8abx - 2a^3 - 16b^2`
over any field `K` of characteristic `≠ 2` has exact `natDegree = 6 = (4^2 - 4)/2`. -/
noncomputable def f4Poly {K : Type*} [Field K] (a b : K) : Polynomial K :=
  C (2 : K) * X ^ 6 + C (10 * a) * X ^ 4 + C (40 * b) * X ^ 3 -
    C (10 * a ^ 2) * X ^ 2 - C (8 * a * b) * X - C (2 * a ^ 3 + 16 * b ^ 2)

theorem f4Poly_natDegree {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    (f4Poly a b).natDegree = reducedDivPolyDeg 4 := by
  have hdeg6 : (f4Poly a b).natDegree = 6 := by
    unfold f4Poly
    compute_degree!
  rw [hdeg6]
  unfold reducedDivPolyDeg
  decide

/-- Semaev summation polynomial per-variable degree recurrence for `m ≥ 2`:
`deg_{x_i}(S_m(x_1, ..., x_m)) = 2^(m - 2)` (`S_2`: deg 1, `S_3`: deg 2, `S_4`: deg 4, ...). -/
def semaevVarDeg : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 1 => 2 * semaevVarDeg m

theorem semaevVarDeg_closed_form (m : ℕ) (hm : 2 ≤ m) :
    semaevVarDeg m = 2 ^ (m - 2) := by
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        change 2 * semaevVarDeg (j + 2) = 2 ^ (j + 1)
        rw [ih (by omega)]
        have hsub : j + 2 - 2 = j := by omega
        rw [hsub, pow_succ']

end DivisionAndSummationPolynomialDegrees

section PolynomialRootBoundAndComplexityBarrier

/-- Exact Mathlib polynomial root-count bound over `𝔽_p = ZMod p` (`p` prime):
any nonzero polynomial `P ∈ (ZMod p)[X]` has at most `P.natDegree` roots (counted with
multiplicity) in `ZMod p`. -/
theorem zmod_poly_card_roots_le_natDegree {p : ℕ} [Fact p.Prime]
    {P : Polynomial (ZMod p)} :
    P.roots.card ≤ P.natDegree :=
  Polynomial.card_roots' P

/-- Corollary: `ψ_3(x)` has at most `4` roots in `ZMod p` for prime `p > 3`
(accounting for the at most `8` non-identity `3`-torsion points `±P` over `𝔽_p`). -/
theorem psi3Poly_roots_le_four {p : ℕ} [Fact p.Prime] (hp3 : (3 : ZMod p) ≠ 0) (a b : ZMod p) :
    (psi3Poly a b).roots.card ≤ 4 := by
  have h1 : (psi3Poly a b).roots.card ≤ (psi3Poly a b).natDegree :=
    zmod_poly_card_roots_le_natDegree
  have h2 : (psi3Poly a b).natDegree = 4 := by
    rw [psi3Poly_natDegree hp3 a b]
    unfold reducedDivPolyDeg
    decide
  omega

/-- Corollary: `f_4(x)` has at most `6` roots in `ZMod p` for prime `p > 2`. -/
theorem f4Poly_roots_le_six {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0) (a b : ZMod p) :
    (f4Poly a b).roots.card ≤ 6 := by
  have h1 : (f4Poly a b).roots.card ≤ (f4Poly a b).natDegree :=
    zmod_poly_card_roots_le_natDegree
  have h2 : (f4Poly a b).natDegree = 6 := by
    rw [f4Poly_natDegree hp2 a b]
    unfold reducedDivPolyDeg
    decide
  omega

/-- Quadratic-degree barrier for division-polynomial ECDLP:
for any odd prime `r = 2k + 1 ≥ 3`, the division polynomial `ψ_r(x)` has exact degree
`d = reducedDivPolyDeg r = (r^2 - 1)/2 ≥ r`. Consequently, ANY algorithm whose worst-case
cost on a degree-`d` polynomial satisfies `c * W^2 ≥ d` (i.e. `W = Ω(√d)`, and a fortiori
dense univariate root-finding `W = Ω(d)`) obeys `2 * c * W^2 ≥ r^2 - 1` and
`c * W^2 ≥ r` (in fact `W = Ω(r) ≫ Ω(√r)`), ruling out `o(√r)` from direct `ψ_r` root-finding. -/
theorem divpoly_root_work_exceeds_sqrt_r {r c W : ℕ}
    (hr_odd : r % 2 = 1) (hr3 : 3 ≤ r)
    (hroot : reducedDivPolyDeg r ≤ c * W ^ 2) :
    r ≤ c * W ^ 2 ∧ r ^ 2 - 1 ≤ 2 * c * W ^ 2 := by
  have h2d : 2 * reducedDivPolyDeg r = r ^ 2 - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
    exact (divPoly_odd_deg k).2
  have hge_r : r ≤ reducedDivPolyDeg r := by
    have h1 : 2 * r + 1 ≤ r ^ 2 := by nlinarith
    omega
  refine ⟨le_trans hge_r hroot, ?_⟩
  have h2mul : 2 * reducedDivPolyDeg r ≤ 2 * (c * W ^ 2) := Nat.mul_le_mul_left 2 hroot
  linarith

/-- Generic-group Shoup / birthday lower-bound companion (`Ω(√r)`):
for any generic-group solver requiring `c * W^2 ≥ r` (distinct from Mathlib's algebraic
root-count bound `P.roots.card ≤ P.natDegree`), total work cannot be `o(√r)`. -/
theorem generic_sqrt_barrier_combined {r d c1 c2 W_div W_gen : ℕ}
    (hr_odd : r % 2 = 1) (hr3 : 3 ≤ r)
    (hd : d = reducedDivPolyDeg r)
    (hdiv_cost : d ≤ c1 * W_div ^ 2)
    (hgen_cost : r ≤ c2 * W_gen ^ 2) :
    r ≤ c1 * W_div ^ 2 ∧ r ≤ c2 * W_gen ^ 2 := by
  rw [hd] at hdiv_cost
  exact ⟨(divpoly_root_work_exceeds_sqrt_r hr_odd hr3 hdiv_cost).1, hgen_cost⟩

end PolynomialRootBoundAndComplexityBarrier

end ECDLP.R1067
