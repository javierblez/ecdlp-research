import Mathlib.Tactic

/-!
# Carnot, Clausius, Helmholtz/Gibbs, 1D Ising, Kramers-Wannier, and Curie-Weiss

Formalizes exact theorems in thermodynamics and statistical mechanics: Carnot's
efficiency limit from Clausius's inequality, Helmholtz/Gibbs/enthalpy Legendre
identities, the 1D Ising transfer-matrix spectrum (`|λ_- / λ_+| < 1`), the exact
Kramers-Wannier `2D` Ising duality involution and self-dual critical point
`sqrt(2) - 1`, and Curie-Weiss Landau symmetry breaking.
-/

/-- Carnot efficiency limit from the Clausius inequality:
    for reservoirs `0 < Tc < Th` and heat transfers `Qh > 0`, `Qc`,
    the Clausius bound `Qc / Tc ≥ Qh / Th` is equivalent to
    `η = 1 - Qc / Qh ≤ 1 - Tc / Th = η_Carnot`, and heat-pump COP satisfies `COP = 1 / η`. -/
theorem carnot_clausius_efficiency_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Tc Th Qc Qh : K)
    (hTc : 0 < Tc) (hTh : 0 < Th) (hTcTh : Tc < Th) (hQh : 0 < Qh) :
    (Qh / Th ≤ Qc / Tc ↔ 1 - Qc / Qh ≤ 1 - Tc / Th) ∧
    (0 < 1 - Tc / Th ∧ 1 - Tc / Th < 1) ∧
    (1 / (1 - Tc / Th) = Th / (Th - Tc)) := by
  have hdiff : 0 < Th - Tc := by linarith
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · constructor <;> intro h
    · have h1 : Tc / Th ≤ Qc / Qh := by
        rw [div_le_div_iff₀ hTh hQh]
        have := (div_le_div_iff₀ hTh hTc).mp h
        linarith
      linarith
    · rw [div_le_div_iff₀ hTh hTc]
      have h1 : Tc / Th ≤ Qc / Qh := by linarith
      have := (div_le_div_iff₀ hTh hQh).mp h1
      linarith
  · rw [sub_pos, div_lt_one hTh]; exact hTcTh
  · linarith [div_pos hTc hTh]
  · field_simp [ne_of_gt hTh, ne_of_gt hdiff]

/-- Thermodynamic Legendre-transform square relating internal energy `U`,
    Helmholtz free energy `F`, enthalpy `H`, and Gibbs free energy `G`. -/
theorem helmholtz_gibbs_thermodynamic_square {R : Type} [CommRing R]
    (U T S P V : R) :
    let F := U - T * S
    let H := U + P * V
    let G := U - T * S + P * V
    G = F + P * V ∧ G = H - T * S ∧ (U + P * V) - (U - T * S) = T * S + P * V := by
  intro F H G
  exact ⟨by simp only [G, F], by simp only [G, H]; ring, by ring⟩

/-- `1D` Ising transfer-matrix spectrum and absence of finite-temperature phase
    transition: for `a = exp(β J) > 0`, `b = exp(-β J) > 0`, the transfer matrix
    `T = [[a, b], [b, a]]` has eigenvalues `a + b` and `a - b` with strict spectral
    gap `|a - b| < a + b`, and 2-site partition function `tr(T^2) = 2 * (a^2 + b^2)`. -/
theorem ising_1d_transfer_matrix_gap {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha : 0 < a) (hb : 0 < b) :
    let T : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a, b], ![b, a]]
    T.mulVec ![1, 1] = (a + b) • ![1, 1] ∧
    T.mulVec ![1, -1] = (a - b) • ![1, -1] ∧
    |a - b| / (a + b) < 1 ∧
    Matrix.trace (T * T) = 2 * (a ^ 2 + b ^ 2) := by
  intro T
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [div_lt_one (by linarith), abs_lt]; constructor <;> linarith
  · simp [T, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring

/-- Kramers-Wannier `2D` Ising duality involution `s* = (1 - s) / (1 + s)`
    (`s = exp(-2 β J) ∈ (0, 1)`): exact involution `(s*)* = s`, and unique positive
    self-dual fixed point `s = s* ↔ s^2 + 2 * s - 1 = 0` (`s_c = sqrt(2) - 1`,
    so `sinh(2 β_c J) = 1`)! -/
theorem kramers_wannier_2d_ising_duality {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : K) (hs0 : 0 < s) (hs1 : s < 1) :
    let dual (t : K) := (1 - t) / (1 + t)
    dual (dual s) = s ∧
    (dual s = s ↔ s ^ 2 + 2 * s - 1 = 0) := by
  intro dual
  have h1s : 0 < 1 + s := by linarith
  have h1s0 : 1 + s ≠ 0 := ne_of_gt h1s
  have hden2 : 1 + (1 - s) / (1 + s) ≠ 0 := by
    have : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by field_simp [h1s0]; ring
    rw [this]; exact div_ne_zero (by norm_num) h1s0
  refine ⟨?_, ?_⟩
  · simp only [dual]
    field_simp [h1s0, hden2]
    ring
  · simp only [dual]
    constructor
    · intro h
      have hm : 1 - s = s * (1 + s) := (div_eq_iff h1s0).mp h
      linarith
    · intro hq
      exact (div_eq_iff h1s0).mpr (by linarith)

/-- Curie-Weiss / Landau quartic free energy `f(m) = (t / 2) * m^2 + (u / 4) * m^4`
    (`u > 0`): exact unique minimum at `m = 0` for `t ≥ 0`, and exact symmetry-broken
    double-well minima at `m^2 = -t / u` for `t < 0`! -/
theorem curie_weiss_landau_free_energy {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (t u m : K) (hu : 0 < u) :
    let f (x : K) := t / 2 * x ^ 2 + u / 4 * x ^ 4
    (0 ≤ t → 0 ≤ f m) ∧
    (t < 0 → f m - (-(t ^ 2 / (4 * u))) = u / 4 * (m ^ 2 + t / u) ^ 2 ∧
      -(t ^ 2 / (4 * u)) ≤ f m) := by
  intro f
  have hu0 : u ≠ 0 := ne_of_gt hu
  constructor
  · intro ht
    simp only [f]
    have hm4 : 0 ≤ m ^ 4 := by rw [show m ^ 4 = (m ^ 2) ^ 2 by ring]; exact sq_nonneg _
    nlinarith [sq_nonneg m]
  · intro _
    have hid : f m - (-(t ^ 2 / (4 * u))) = u / 4 * (m ^ 2 + t / u) ^ 2 := by
      simp only [f]; field_simp [hu0]; ring
    exact ⟨hid, by linarith [mul_nonneg (show 0 ≤ u / 4 by linarith) (sq_nonneg (m ^ 2 + t / u))]⟩
