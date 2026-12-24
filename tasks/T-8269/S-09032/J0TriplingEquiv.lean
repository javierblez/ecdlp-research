import Mathlib.Tactic

/-!
# T-8269: j = 0 Tripling Abscissa Equivalence (Division Polynomials vs Dual 3-Isogeny)

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R395J0`:
1. `H1` — over any commutative ring `R`, for `(x, y)` on `E_b : y^2 = x^3 + b` (`u = x^3`),
   proves `9*u*(u + 4*b)^2 - 8*y^2*(u^2 + 20*b*u - 8*b^2) = u^3 - 96*b*u^2 + 48*b^2*u + 64*b^3`
   and `u^3 - 96*b*u^2 + 48*b^2*u + 64*b^3 = (u + 4*b)^3 - 108*b*u^2`.
2. `divpoly_tripling_eq_rational` — over any field `F` (`3 ≠ 0, x ≠ 0, x^3 + 4*b ≠ 0`),
   proves the division-polynomial tripling abscissa `x - ψ_2*ψ_4 / ψ_3^2` equals
   `N_3(b, x^3) / D_3(b, x)`.
3. `dual_3isogeny_eq_divpoly_tripling` — over any field `F` (`3 ≠ 0, x ≠ 0, x^3 + 4*b ≠ 0`),
   proves the dual Vélu 3-isogeny composition `ψ_hat(ψ(x))` with `x' = (x^3 + 4*b) / x^2`
   equals both `N_3(b, x^3) / D_3(b, x)` and `x - ψ_2*ψ_4 / ψ_3^2`.
4. `tripling_numerator_cm_invariant` — proves `N_3(b, (β*x)^3) = N_3(b, x^3)` whenever
   `β^2 + β + 1 = 0`.
-/

namespace ECDLP.R395J0

/-- Tripling numerator polynomial `N_3(b, u) = u^3 - 96*b*u^2 + 48*b^2*u + 64*b^3`. -/
def N3 {R : Type*} [CommRing R] (b u : R) : R :=
  u ^ 3 - 96 * b * u ^ 2 + 48 * b ^ 2 * u + 64 * b ^ 3

/-- Tripling denominator `D_3(b, x) = 9*x^2*(x^3 + 4*b)^2 = ψ_3(x)^2`. -/
def D3 {R : Type*} [CommRing R] (b x : R) : R :=
  9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2

/-- **T-8269 target theorem `ECDLP.R395J0.H1`**: exact algebraic equivalence of the
division-polynomial tripling numerator and the dual-3-isogeny numerator over any
commutative ring. -/
theorem H1 {R : Type*} [CommRing R] (b x y : R)
    (hE : y ^ 2 = x ^ 3 + b) :
    let u : R := x ^ 3
    9 * u * (u + 4 * b) ^ 2 - 8 * y ^ 2 * (u ^ 2 + 20 * b * u - 8 * b ^ 2) =
      u ^ 3 - 96 * b * u ^ 2 + 48 * b ^ 2 * u + 64 * b ^ 3 ∧
    u ^ 3 - 96 * b * u ^ 2 + 48 * b ^ 2 * u + 64 * b ^ 3 =
      (u + 4 * b) ^ 3 - 108 * b * u ^ 2 := by
  intro u
  constructor
  · dsimp only [u]
    rw [hE]
    ring
  · ring

/-- Exact field-level equality between the division-polynomial tripling abscissa
`x - ψ_2*ψ_4 / ψ_3^2` and `N_3(b, x^3) / D_3(b, x)`. -/
theorem divpoly_tripling_eq_rational {F : Type*} [Field F]
    (b x y : F) (h3 : (3 : F) ≠ 0) (hx : x ≠ 0) (hu4b : x ^ 3 + 4 * b ≠ 0)
    (hE : y ^ 2 = x ^ 3 + b) :
    x - (2 * y) * (4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)) /
        (3 * x * (x ^ 3 + 4 * b)) ^ 2 =
      N3 b (x ^ 3) / D3 b x := by
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have hD : (3 * x * (x ^ 3 + 4 * b)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h3 hx) hu4b)
  have hD3 : D3 b x ≠ 0 := by
    dsimp only [D3]
    exact mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 2 hx)) (pow_ne_zero 2 hu4b)
  dsimp only [N3, D3] at hD3 ⊢
  field_simp [hD, hD3]
  ring_nf
  rw [hE]
  ring

/-- Exact field-level agreement between the dual Vélu 3-isogeny composition `ψ_hat(ψ(x))`
(where `ψ(x) = (x^3 + 4*b)/x^2` maps `E_b → E_{-27b}` and `ψ_hat(x') = (x'^3 - 108*b)/(9*x'^2)`)
and the division-polynomial tripling abscissa `N_3(b, x^3) / D_3(b, x)`. -/
theorem dual_3isogeny_eq_divpoly_tripling {F : Type*} [Field F]
    (b x y : F) (h3 : (3 : F) ≠ 0) (hx : x ≠ 0) (hu4b : x ^ 3 + 4 * b ≠ 0)
    (hE : y ^ 2 = x ^ 3 + b) :
    let x' : F := (x ^ 3 + 4 * b) / x ^ 2
    (x' ^ 3 + 4 * (-27 * b)) / (9 * x' ^ 2) = N3 b (x ^ 3) / D3 b x ∧
    (x' ^ 3 + 4 * (-27 * b)) / (9 * x' ^ 2) =
      x - (2 * y) * (4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)) /
        (3 * x * (x ^ 3 + 4 * b)) ^ 2 := by
  intro x'
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hx' : x' ≠ 0 := div_ne_zero hu4b hx2
  have hden1 : 9 * x' ^ 2 ≠ 0 := mul_ne_zero h9 (pow_ne_zero 2 hx')
  have hD3 : D3 b x ≠ 0 := by
    dsimp only [D3]
    exact mul_ne_zero (mul_ne_zero h9 hx2) (pow_ne_zero 2 hu4b)
  have hmain : (x' ^ 3 + 4 * (-27 * b)) / (9 * x' ^ 2) = N3 b (x ^ 3) / D3 b x := by
    dsimp only [x', N3, D3] at hden1 hD3 ⊢
    field_simp [h9, hx, hx2, hu4b, hden1, hD3]
    ring
  refine ⟨hmain, ?_⟩
  rw [hmain]
  exact (divpoly_tripling_eq_rational b x y h3 hx hu4b hE).symm

/-- Exact CM `φ`-invariance of the tripling numerator `N_3(b, x^3)` whenever
`β^2 + β + 1 = 0`. -/
theorem tripling_numerator_cm_invariant {R : Type*} [CommRing R] (b x beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    N3 b ((beta * x) ^ 3) = N3 b (x ^ 3) := by
  have hb3 : beta ^ 3 = 1 := by linear_combination (beta - 1) * hbeta
  have hcube : (beta * x) ^ 3 = x ^ 3 := by
    calc
      (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = x ^ 3 := by rw [hb3, one_mul]
  rw [hcube]

end ECDLP.R395J0
