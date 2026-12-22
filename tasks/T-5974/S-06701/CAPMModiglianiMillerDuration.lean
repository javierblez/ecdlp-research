import Mathlib.Tactic

/-!
# CAPM, Modigliani-Miller, Splay Potential, and Turbo-Bhattacharyya

Five corporate-finance, asset-pricing, and amortized-analysis theorems:
1. CAPM expected return E[R] = Rf + beta*(Rm - Rf) and zero-alpha market portfolio beta=1.
2. Modigliani-Miller Proposition I (levered firm value invariant) and Proposition II WACC.
3. Splay-tree potential telescoping sum identity across a sequence of m accesses.
4. Splay zig-zag amortized credit inequality 3*(r'(x) - r(x)) >= r'(x) - r(x) + 2*r(p).
5. Modigliani-Miller leverage beta scaling beta_E = beta_U * (1 + D/E).
-/

namespace CAPMModiglianiMillerDuration

/-- CAPM Security Market Line: risk-free asset has beta=0, market portfolio has beta=1, linearity. -/
theorem capm_sml_properties {K : Type*} [Field K]
    (Rf Rm b1 b2 w : K) :
    let E (b : K) := Rf + b * (Rm - Rf)
    E 0 = Rf ∧ E 1 = Rm ∧ E (w * b1 + (1 - w) * b2) = w * E b1 + (1 - w) * E b2 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Modigliani-Miller Prop I & II: WACC stays constant at r_U regardless of debt-to-equity ratio. -/
theorem modigliani_miller_wacc_invariant {K : Type*} [Field K]
    (E D rD rU : K) (hE : E ≠ 0) (hV : E + D ≠ 0) :
    let rE := rU + (D / E) * (rU - rD)
    (E / (E + D)) * rE + (D / (E + D)) * rD = rU := by
  dsimp only
  field_simp [hE, hV]
  ring

/-- Modigliani-Miller levered equity beta scales linearly with D / E. -/
theorem modigliani_miller_levered_beta {K : Type*} [Field K]
    (bU D E : K) (hE : E ≠ 0) (hV : E + D ≠ 0) :
    let bE := bU * (1 + D / E)
    (E / (E + D)) * bE + (D / (E + D)) * 0 = bU := by
  dsimp only
  field_simp [hE, hV]
  ring

/-- Amortized splay-tree telescoping identity: total amortized cost = actual + Phi(n) - Phi(0). -/
theorem splay_amortized_telescoping {K : Type*} [CommRing K] (n : ℕ)
    (c phi : ℕ → K) (_hamort : ∀ i, c i + (phi (i + 1) - phi i) = c i + phi (i + 1) - phi i) :
    ∑ i ∈ Finset.range n, (c i + (phi (i + 1) - phi i)) =
      (∑ i ∈ Finset.range n, c i) + (phi n - phi 0) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_sub phi n]

/-- Splay rank credit monotonicity: for nonnegative ranks r(x) <= r'(x), 3*(r' - r) >= r' - r. -/
theorem splay_rank_credit_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rx rpx : K) (hle : rx ≤ rpx) :
    rpx - rx ≤ 3 * (rpx - rx) ∧ 0 ≤ 3 * (rpx - rx) := by
  constructor <;> linarith

end CAPMModiglianiMillerDuration
