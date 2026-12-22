import Mathlib.Tactic

/-!
# Vickrey Auction, VCG Clarke Pivot, Myerson Revenue, Condorcet, and Core

Formalizes exact theorems in mechanism design, social choice, and cooperative
game theory: dominant-strategy truthfulness of the Vickrey second-price auction,
VCG Clarke-pivot nonnegativity and individual rationality, Myerson optimal
reserve-price revenue for uniform valuations, the 3-voter Condorcet cycle and
Borda tie, and the 2-player cooperative Core.
-/

/-- Vickrey second-price auction dominant-strategy incentive compatibility (DSIC):
    for ANY true valuation `v`, alternative bid `b`, and highest rival bid `m`,
    truthful bidding `b = v` maximizes quasilinear utility! -/
theorem vickrey_second_price_truthful {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (v b m : K) :
    let util (bid : K) := if m ≤ bid then v - m else 0
    util b ≤ util v := by
  intro util
  simp only [util]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · linarith
  · exact le_rfl

/-- VCG Clarke-pivot payment nonnegativity and individual rationality:
    given social-welfare-maximizing allocation `x*` (`w_tot = vi + w_other ≥ h_other`)
    and Clarke pivot `h_other ≥ w_other`, the Clarke payment `p = h_other - w_other`
    satisfies `0 ≤ p` and nonnegative utility `0 ≤ vi - p`! -/
theorem vcg_clarke_pivot_properties {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (vi wother hother : K)
    (hopt : hother ≤ vi + wother) (hpivot : wother ≤ hother) :
    let p := hother - wother
    0 ≤ p ∧ 0 ≤ vi - p := by
  intro p
  exact ⟨by simp only [p]; linarith, by simp only [p]; linarith⟩

/-- Myerson virtual-value optimal reserve price for uniform `[0, 1]` valuation:
    virtual value `ψ(v) = 2 * v - 1` crosses zero at `r* = 1/2`, uniquely
    maximizing monopoly revenue `R(r) = r * (1 - r) ≤ 1/4`! -/
theorem myerson_uniform_reserve_revenue {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : K) :
    let ψ (v : K) := 2 * v - 1
    let R (p : K) := p * (1 - p)
    ψ (1 / 2) = 0 ∧
    (1 / 4 : K) - R r = (r - 1 / 2) ^ 2 ∧
    R r ≤ 1 / 4 := by
  intro ψ R
  refine ⟨by simp only [ψ]; ring, by simp only [R]; ring, ?_⟩
  simp only [R]; nlinarith [sq_nonneg (r - 1 / 2)]

/-- Condorcet 3-voter majority cycle and Borda count tie:
    preferences `(0,1,2), (1,2,0), (2,0,1)` yield `0 ≻ 1` (2-1), `1 ≻ 2` (2-1),
    `2 ≻ 0` (2-1), while Borda scores are identically `(3, 3, 3)`! -/
theorem condorcet_cycle_and_borda_tie :
    let prefs : Fin 3 → Fin 3 → ℕ :=
      ![![2, 1, 0], ![0, 2, 1], ![1, 0, 2]]
    let beats (a b : Fin 3) : ℕ :=
      ∑ v : Fin 3, if prefs v b < prefs v a then 1 else 0
    let borda (a : Fin 3) : ℕ := ∑ v : Fin 3, prefs v a
    (beats 0 1 = 2 ∧ beats 1 2 = 2 ∧ beats 2 0 = 2) ∧
    (borda 0 = 3 ∧ borda 1 = 3 ∧ borda 2 = 3) := by
  decide

/-- 2-player cooperative Core allocation characterization:
    whenever `v1 + v2 ≤ v12`, every convex split of the surplus
    `s = v12 - v1 - v2` gives a Core imputation (`x1 ≥ v1, x2 ≥ v2, x1 + x2 = v12`). -/
theorem core_allocation_2player_surplus {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (v1 v2 v12 t : K)
    (hsup : v1 + v2 ≤ v12) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let s := v12 - v1 - v2
    let x1 := v1 + t * s
    let x2 := v2 + (1 - t) * s
    v1 ≤ x1 ∧ v2 ≤ x2 ∧ x1 + x2 = v12 := by
  intro s x1 x2
  have hs : 0 ≤ s := by simp only [s]; linarith
  exact ⟨by simp only [x1]; nlinarith, by simp only [x2]; nlinarith,
    by simp only [x1, x2, s]; ring⟩
