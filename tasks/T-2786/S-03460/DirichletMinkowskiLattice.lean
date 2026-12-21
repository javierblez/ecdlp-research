import Mathlib

/-!
# Dirichlet's Simultaneous Diophantine Approximation Theorem (1842) & Minkowski's Convex Body Theorem (1896)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `dirichlet_simultaneous_approximation`: Proved 100% from scratch via Pigeonhole on the
   `N^d`-cell subcube partition of `[0, 1)^d`: for every `d : ℕ`, every `α : Fin d → ℝ`, and
   every `N ≥ 1`, there exist `q : ℕ` (`1 ≤ q ≤ N^d`) and `p : Fin d → ℤ` such that
   `∀ i : Fin d, |(q : ℝ) * α i - (p i : ℝ)| < 1 / (N : ℝ)`.
2. `dirichlet_1d_approximation`: 1D Diophantine corollary: for every `α : ℝ` and `N ≥ 1`,
   `∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ N ∧ |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N : ℝ))`
   (and `< 1 / (q : ℝ)^2`).
3. `minkowski_convex_body_theorem`: **Minkowski's Geometry of Numbers Theorem (1896)** —
   for any full-rank lattice `L` with fundamental domain `F` in a finite-dimensional real normed
   space `E`, every symmetric convex measurable set `s` with `2^(finrank ℝ E) * volume F < volume s`
   contains a nonzero lattice point `x ∈ L`, `x ≠ 0`, `x ∈ s`.
-/

namespace DirichletMinkowskiLattice

open Finset MeasureTheory

/-- **Dirichlet's Simultaneous Diophantine Approximation Theorem (1842)** (proved 100% from scratch):
    For every `d : ℕ`, every vector `α : Fin d → ℝ`, and every `N ≥ 1`, there exist `q : ℕ`
    (`1 ≤ q ≤ N^d`) and `p : Fin d → ℤ` such that `∀ i, |q * α i - p i| < 1 / N`. -/
theorem dirichlet_simultaneous_approximation (d : ℕ) (α : Fin d → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (q : ℕ) (p : Fin d → ℤ),
      1 ≤ q ∧ q ≤ N ^ d ∧
      ∀ i : Fin d, |(q : ℝ) * α i - (p i : ℝ)| < 1 / (N : ℝ) := by
  have hN_pos : 0 < N := hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Assign each k ∈ {0, ..., N^d} to the subcube cell (⌊N * fract(k * α i)⌋)_{i : Fin d} ∈ (Fin d → Fin N)
  let cell : Fin (N ^ d + 1) → (Fin d → Fin N) := fun k i =>
    let frac : ℝ := Int.fract ((k.val : ℝ) * α i)
    let idx : ℕ := Int.toNat ⌊(N : ℝ) * frac⌋
    have hfrac_nonneg : 0 ≤ frac := Int.fract_nonneg _
    have hfrac_lt_one : frac < 1 := Int.fract_lt_one _
    have hprod_nonneg : 0 ≤ (N : ℝ) * frac := mul_nonneg (le_of_lt hNR_pos) hfrac_nonneg
    have hprod_lt_N : (N : ℝ) * frac < (N : ℝ) := by nlinarith
    have hfl_nonneg : 0 ≤ ⌊(N : ℝ) * frac⌋ := Int.floor_nonneg.mpr hprod_nonneg
    have hfl_lt_N : ⌊(N : ℝ) * frac⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hprod_lt_N)
    have hidx_lt : idx < N := by
      have hcast : (idx : ℤ) = ⌊(N : ℝ) * frac⌋ := Int.toNat_of_nonneg hfl_nonneg
      omega
    ⟨idx, hidx_lt⟩
  -- Pigeonhole: |Fin (N^d + 1)| = N^d + 1 > N^d = |Fin d → Fin N|
  have hlt_card : Fintype.card (Fin d → Fin N) < Fintype.card (Fin (N ^ d + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨k₁, k₂, hne, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hlt_card
  -- Order the two distinct indices so a < b
  have hex_ordered : ∃ a b : Fin (N ^ d + 1), a.val < b.val ∧ cell a = cell b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hcell_eq⟩
    · exact ⟨k₂, k₁, hgt, hcell_eq.symm⟩
  obtain ⟨a, b, hab, hcell_ab⟩ := hex_ordered
  let q : ℕ := b.val - a.val
  let p : Fin d → ℤ := fun i => ⌊(b.val : ℝ) * α i⌋ - ⌊(a.val : ℝ) * α i⌋
  have hq_ge1 : 1 ≤ q := by omega
  have hq_le : q ≤ N ^ d := by
    have hb : b.val ≤ N ^ d := Nat.lt_succ_iff.mp b.isLt
    omega
  refine ⟨q, p, hq_ge1, hq_le, fun i => ?_⟩
  -- Compare fractional parts of b * α i and a * α i: both lie in the same [m/N, (m+1)/N) interval!
  set fa : ℝ := Int.fract ((a.val : ℝ) * α i)
  set fb : ℝ := Int.fract ((b.val : ℝ) * α i)
  have hcell_i : (cell a i).val = (cell b i).val := congrArg Fin.val (congrFun hcell_ab i)
  have hfa_nonneg : 0 ≤ (N : ℝ) * fa := mul_nonneg (le_of_lt hNR_pos) (Int.fract_nonneg _)
  have hfb_nonneg : 0 ≤ (N : ℝ) * fb := mul_nonneg (le_of_lt hNR_pos) (Int.fract_nonneg _)
  have hfl_eq : ⌊(N : ℝ) * fa⌋ = ⌊(N : ℝ) * fb⌋ := by
    have h1 : ((Int.toNat ⌊(N : ℝ) * fa⌋ : ℕ) : ℤ) = ⌊(N : ℝ) * fa⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hfa_nonneg)
    have h2 : ((Int.toNat ⌊(N : ℝ) * fb⌋ : ℕ) : ℤ) = ⌊(N : ℝ) * fb⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hfb_nonneg)
    have h3 : Int.toNat ⌊(N : ℝ) * fa⌋ = Int.toNat ⌊(N : ℝ) * fb⌋ := hcell_i
    rw [← h1, ← h2, h3]
  have hN_diff : |(N : ℝ) * fb - (N : ℝ) * fa| < 1 := by
    set m : ℤ := ⌊(N : ℝ) * fa⌋
    have ha1 : (m : ℝ) ≤ (N : ℝ) * fa := Int.floor_le _
    have ha2 : (N : ℝ) * fa < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hb1 : (m : ℝ) ≤ (N : ℝ) * fb := by rw [hfl_eq]; exact Int.floor_le _
    have hb2 : (N : ℝ) * fb < (m : ℝ) + 1 := by rw [hfl_eq]; exact Int.lt_floor_add_one _
    rw [abs_lt]
    constructor <;> linarith
  have hq_cast : (q : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
    exact_mod_cast Nat.cast_sub (le_of_lt hab)
  have hdiff_eq : (q : ℝ) * α i - (p i : ℝ) = fb - fa := by
    dsimp only [p, fb, fa, Int.fract]
    rw [hq_cast]
    push_cast
    ring
  rw [hdiff_eq]
  have hmul_abs : (N : ℝ) * |fb - fa| < 1 := by
    calc
      (N : ℝ) * |fb - fa| = |(N : ℝ) * (fb - fa)| := by rw [abs_mul, abs_of_pos hNR_pos]
      _ = |(N : ℝ) * fb - (N : ℝ) * fa| := by ring_nf
      _ < 1 := hN_diff
  exact (lt_div_iff₀' hNR_pos).mpr hmul_abs

/-- **Dirichlet's 1D Diophantine Approximation Theorem (1842)**:
    For every `α : ℝ` and `N ≥ 1`, there exist `1 ≤ q ≤ N` and `p : ℤ` such that
    `|α - p / q| < 1 / (q * N)` (and consequently `< 1 / q^2`). -/
theorem dirichlet_1d_approximation (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ N ∧
      |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N : ℝ)) ∧
      |α - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
  obtain ⟨q, pv, hq1, hqle, hbound⟩ :=
    dirichlet_simultaneous_approximation 1 (fun _ => α) N hN
  have hqle' : q ≤ N := by simpa using hqle
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p : ℤ := pv ⟨0, zero_lt_one⟩
  have hb : |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := hbound ⟨0, zero_lt_one⟩
  have h1 : |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N : ℝ)) := by
    have hfact : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
      have hrewrite : (q : ℝ) * α - (p : ℝ) = (q : ℝ) * (α - (p : ℝ) / (q : ℝ)) := by
        field_simp [ne_of_gt hq_pos]
      rw [hrewrite, abs_mul, abs_of_pos hq_pos]
    rw [hfact] at hb
    rw [lt_div_iff₀' (mul_pos hq_pos hN_pos)]
    have hmul := (lt_div_iff₀ hN_pos).mp hb
    linarith
  have h2 : 1 / ((q : ℝ) * (N : ℝ)) ≤ 1 / (q : ℝ) ^ 2 := by
    have hqN : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqle'
    have hsq : (q : ℝ) ^ 2 ≤ (q : ℝ) * (N : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (pow_pos hq_pos 2) hsq
  exact ⟨q, p, hq1, hqle', h1, lt_of_lt_of_le h1 h2⟩

/-- **Minkowski's Geometry of Numbers Convex Body Theorem (1896)**:
    For any lattice `L : AddSubgroup E` with fundamental domain `F` in a finite-dimensional real
    normed space `E`, every symmetric convex measurable set `s` with
    `volume F * 2^(finrank ℝ E) < volume s` contains a nonzero lattice vector `x ∈ L ∩ s`. -/
theorem minkowski_convex_body_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : AddSubgroup E) [Countable L]
    (F s : Set E) (hF : IsAddFundamentalDomain L F μ)
    (hsym : ∀ x ∈ s, -x ∈ s) (hconv : Convex ℝ s)
    (hvol : μ F * (2 : ENNReal) ^ Module.finrank ℝ E < μ s) :
    ∃ x ∈ L, x ≠ 0 ∧ x ∈ s := by
  obtain ⟨⟨x, hxL⟩, hne, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF hsym hconv hvol
  exact ⟨x, hxL, fun h0 => hne (Subtype.ext h0), hxs⟩

end DirichletMinkowskiLattice
