import Mathlib.Tactic

/-!
# T-8146: `√(-3) = 2*β + 1` isomorphism `E_{-27 b} ≅ E_b` realizing `[2*φ + 1]`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R386J0` proving:
1. `ECDLP.R386J0.H3`: whenever `p ∣ (β^2 + β + 1)` with `s = 2*β + 1`:
   - `p ∣ (s^2 + 3)`,
   - `p ∣ (s^6 + 27)`,
   - whenever `p ∣ (Y^2 - (X^3 - 27*b))`, `p ∣ (Y^2 - (X^3 + s^6*b))`.
2. `ECDLP.R386J0.sqrt_neg3_iso_on_Eb`: over any `Field F` with `β^2 + β + 1 = 0` and
   `s = 2*β + 1 ≠ 0`, the scaling isomorphism `ι(X, Y) = (X / s^2, Y / s^3)` maps
   `E_{-27 b} : Y^2 = X^3 - 27*b` onto `E_b : y^2 = x^3 + b`.
3. `ECDLP.R386J0.iso_comp_velu3_eq_2phi_plus_1`: proves via the identity
   `2*φ + 1 = φ - φ^2` (since `φ^2 + φ + 1 = 0`) that for any `(x, y)` on `E_b` with
   `x ≠ 0`, the composite `ι(ψ(x, y)) = ((x^3 + 4*b)/(s^2 * x^2), y*(x^3 - 8*b)/(s^3 * x^3))`
   equals the exact chord-and-tangent elliptic-curve sum `(β*x, y) + (β^2*x, -y) = [2*φ + 1](x, y)`
   in BOTH `x` and `y` coordinates identically.
4. `ECDLP.R386J0.endomorphism_2phi_plus_1_sq_eq_neg3`: in any commutative ring where
   `ω^2 + ω + 1 = 0`, `(2*ω + 1)^2 = -3` (certifying degree `N(2*ω + 1) = 3`).
-/

namespace ECDLP.R386J0

/-- **T-8146 target theorem `ECDLP.R386J0.H3`**:
Whenever `p ∣ (β^2 + β + 1)`, setting `s = 2*β + 1`:
1. `p ∣ (s^2 + 3)`,
2. `p ∣ (s^6 + 27)`,
3. for any `(X, Y)` with `p ∣ (Y^2 - (X^3 - 27*b))`, `p ∣ (Y^2 - (X^3 + s^6*b))`. -/
theorem H3 (p β X Y b : ℤ) (hβ : p ∣ (β ^ 2 + β + 1)) :
    let s : ℤ := 2 * β + 1
    p ∣ (s ^ 2 + 3) ∧
    p ∣ (s ^ 6 + 27) ∧
    (p ∣ (Y ^ 2 - (X ^ 3 - 27 * b)) → p ∣ (Y ^ 2 - (X ^ 3 + s ^ 6 * b))) := by
  intro s
  rcases hβ with ⟨q, hq⟩
  have hs2 : p ∣ (s ^ 2 + 3) := ⟨4 * q, by dsimp only [s]; linear_combination 4 * hq⟩
  rcases hs2 with ⟨q2, hq2⟩
  have hs6 : p ∣ (s ^ 6 + 27) :=
    ⟨(s ^ 4 - 3 * s ^ 2 + 9) * q2, by linear_combination (s ^ 4 - 3 * s ^ 2 + 9) * hq2⟩
  refine ⟨⟨q2, hq2⟩, hs6, ?_⟩
  intro hE'
  rcases hE' with ⟨qE, hqE⟩
  rcases hs6 with ⟨q6, hq6⟩
  refine ⟨qE - b * q6, ?_⟩
  linear_combination hqE - b * hq6

/-- Field-level isomorphism `ι : E_{-27 b} → E_b` via `(X, Y) ↦ (X / s^2, Y / s^3)`
where `s = 2*β + 1` and `β^2 + β + 1 = 0`. -/
theorem sqrt_neg3_iso_on_Eb {F : Type*} [Field F] (β X Y b : F)
    (hβ : β ^ 2 + β + 1 = 0)
    (hs : 2 * β + 1 ≠ 0)
    (hE' : Y ^ 2 = X ^ 3 - 27 * b) :
    let s : F := 2 * β + 1
    (Y / s ^ 3) ^ 2 = (X / s ^ 2) ^ 3 + b := by
  intro s
  have hs' : s ≠ 0 := hs
  have hs2 : s ^ 2 = -3 := by dsimp only [s]; linear_combination 4 * hβ
  have hs6 : s ^ 6 = -27 := by
    calc
      s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (-3) ^ 3 := by rw [hs2]
      _ = -27 := by ring
  have h27 : (27 : F) ≠ 0 := neg_ne_zero.mp (by rw [← hs6]; exact pow_ne_zero 6 hs')
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  norm_num only
  rw [hE', hs6]
  field_simp [h27]
  ring

/-- Exact realization of the degree-3 endomorphism `[2*φ + 1] = φ - φ^2` via `ι ∘ ψ`:
on `E_b : y^2 = x^3 + b` over any `Field F` with `β^2 + β + 1 = 0`, `s = 2*β + 1 ≠ 0`, `x ≠ 0`:
the composite `ι(ψ(x, y)) = ((x^3 + 4*b)/(s^2 * x^2), y*(x^3 - 8*b)/(s^3 * x^3))`
equals the chord-and-tangent elliptic-curve sum `(β*x, y) + (β^2*x, -y) = φ(P) + (-φ^2(P))`
in both `x` and `y` coordinates identically. -/
theorem iso_comp_velu3_eq_2phi_plus_1 {F : Type*} [Field F] (β x y b : F)
    (hβ : β ^ 2 + β + 1 = 0)
    (hs : 2 * β + 1 ≠ 0)
    (hx : x ≠ 0)
    (hE : y ^ 2 = x ^ 3 + b) :
    let s : F := 2 * β + 1
    -- Composite η = ι ∘ ψ
    let X : F := (x ^ 3 + 4 * b) / x ^ 2
    let Y : F := y * (x ^ 3 - 8 * b) / x ^ 3
    let x_eta : F := X / s ^ 2
    let y_eta : F := Y / s ^ 3
    -- Chord addition φ(P) + (-φ^2(P)) = (β*x, y) + (β^2*x, -y)
    let lam : F := (-y - y) / (β ^ 2 * x - β * x)
    let x_sum : F := lam ^ 2 - β * x - β ^ 2 * x
    let y_sum : F := lam * (β * x - x_sum) - y
    x_eta = x_sum ∧ y_eta = y_sum := by
  intro s X Y x_eta y_eta lam x_sum y_sum
  set S : F := 2 * β + 1 with hS_def
  have hS : S ≠ 0 := hs
  have hS2 : S ^ 2 = -3 := by rw [hS_def]; linear_combination 4 * hβ
  have hS3 : S ^ 3 = -3 * S := by
    calc
      S ^ 3 = S ^ 2 * S := by ring
      _ = -3 * S := by rw [hS2]
  have hdx : β ^ 2 * x - β * x = -(S * x) := by rw [hS_def]; linear_combination x * hβ
  have hlam : lam = 2 * y / (S * x) := by
    dsimp only [lam]
    rw [hdx]
    field_simp [hS, hx]
    ring
  have hx_eta_S : x_eta = (x ^ 3 + 4 * b) / (S ^ 2 * x ^ 2) := by
    dsimp only [x_eta, X, s]
    rw [← hS_def]
    field_simp [hS, hx]
  have hy_eta_S : y_eta = y * (x ^ 3 - 8 * b) / (S ^ 3 * x ^ 3) := by
    dsimp only [y_eta, Y, s]
    rw [← hS_def]
    field_simp [hS, hx]
  have hx_eq : x_eta = x_sum := by
    rw [hx_eta_S]
    dsimp only [x_sum]
    rw [hlam]
    field_simp [hS, hx]
    rw [hE, hS2]
    linear_combination (-3 * x ^ 3) * hβ
  refine ⟨hx_eq, ?_⟩
  dsimp only [y_sum]
  rw [hy_eta_S, ← hx_eq, hx_eta_S, hlam]
  field_simp [hS, hx]
  have h2β_sub_S : 2 * β - S = -1 := by rw [hS_def]; ring
  rw [hS3, hS2]
  linear_combination (-3 * x ^ 3 * y) * h2β_sub_S

/-- Algebraic square identity in `ℤ[ω]`: whenever `ω^2 + ω + 1 = 0`,
`(2*ω + 1)^2 = -3` and `2*ω + 1 = ω - ω^2`. -/
theorem endomorphism_2phi_plus_1_sq_eq_neg3 {R : Type*} [CommRing R] (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (2 * ω + 1) ^ 2 = -3 ∧ 2 * ω + 1 = ω - ω ^ 2 := by
  constructor
  · linear_combination 4 * hω
  · linear_combination hω

end ECDLP.R386J0
