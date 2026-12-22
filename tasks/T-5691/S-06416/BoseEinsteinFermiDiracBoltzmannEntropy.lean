import Mathlib.Tactic

/-!
# Bose-Einstein, Fermi-Dirac, Maxwell-Boltzmann, and Quantum Entropy

Formalizes exact algebraic identities in quantum statistical mechanics and
quantum entropy: Fermi-Dirac particle-hole symmetry `f(x) + f(-x) = 1`, the
strict Bose-Einstein > Maxwell-Boltzmann > Fermi-Dirac occupation hierarchy,
the 2-level Schottky heat-capacity peak, binomial Boltzmann multiplicity
symmetry, and the Araki-Lieb quantum entropy triangle cone.
-/

/-- Fermi-Dirac particle-hole symmetry:
    for ANY Boltzmann factor `e > 0`, `f(e) = 1 / (1 + e)` lies strictly in `(0, 1)`
    and satisfies `f(e) + f(1 / e) = 1` (exact symmetry around chemical potential `μ`)! -/
theorem fermi_dirac_particle_hole_symmetry {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e : K) (he : 0 < e) :
    let f (u : K) := 1 / (1 + u)
    0 < f e ∧ f e < 1 ∧ f e + f (1 / e) = 1 := by
  intro f
  have h1e : 0 < 1 + e := by linarith
  have hinv : 0 < 1 + 1 / e := by linarith [div_pos one_pos he]
  refine ⟨div_pos one_pos h1e, (div_lt_one h1e).mpr (by linarith), ?_⟩
  simp only [f]
  field_simp [ne_of_gt he, ne_of_gt h1e, ne_of_gt hinv]
  ring

/-- Strict quantum-statistics occupation hierarchy for `e = exp(β(ε - μ)) > 1`:
    Fermi-Dirac `<` Maxwell-Boltzmann `<` Bose-Einstein:
    `1 / (e + 1) < 1 / e < 1 / (e - 1)`, plus exact stimulated-emission identity
    `n_B + 1 = e * n_B`! -/
theorem quantum_statistics_occupation_hierarchy {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e : K) (he : 1 < e) :
    1 / (e + 1) < 1 / e ∧
    1 / e < 1 / (e - 1) ∧
    1 / (e - 1) + 1 = e * (1 / (e - 1)) := by
  have he0 : 0 < e := by linarith
  have hm : 0 < e - 1 := by linarith
  have hp : 0 < e + 1 := by linarith
  refine ⟨div_lt_div_of_pos_left one_pos he0 (by linarith),
    div_lt_div_of_pos_left one_pos hm (by linarith), ?_⟩
  field_simp [ne_of_gt hm]
  ring

/-- Two-level Maxwell-Boltzmann partition function `Z = 1 + e` (`e = exp(-β Δ) > 0`):
    mean energy `E = Δ * e / (1 + e)` and energy variance (Schottky anomaly!)
    `Var(E) = Δ^2 * e / (1 + e)^2 ≤ Δ^2 / 4`. -/
theorem maxwell_boltzmann_schottky_peak {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Δ e : K) (he : 0 < e) :
    let E := Δ * e / (1 + e)
    let E2 := Δ ^ 2 * e / (1 + e)
    E2 - E ^ 2 = Δ ^ 2 * e / (1 + e) ^ 2 ∧
    Δ ^ 2 * e / (1 + e) ^ 2 ≤ Δ ^ 2 / 4 := by
  intro E E2
  have h1e : 0 < 1 + e := by linarith
  have h1e0 : 1 + e ≠ 0 := ne_of_gt h1e
  refine ⟨by simp only [E, E2]; field_simp [h1e0]; ring, ?_⟩
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero h1e0) (by norm_num : (0 : K) < 4)]
  nlinarith [sq_nonneg (e - 1), sq_nonneg Δ]

/-- Boltzmann microstate multiplicity symmetry `Ω(N, k) = Ω(N, N - k)` and
    exact 2-box entropy doubling ratio `C(4, 2) = 6`, `C(6, 3) = 20`, `C(8, 4) = 70`. -/
theorem boltzmann_entropy_multiplicity (N k : ℕ) (hk : k ≤ N) :
    Nat.choose N k = Nat.choose N (N - k) ∧
    Nat.choose 4 2 = 6 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 8 4 = 70 := by
  exact ⟨(Nat.choose_symm hk).symm, by norm_num [Nat.choose],
    by norm_num [Nat.choose], by norm_num [Nat.choose]⟩

/-- Araki-Lieb triangle inequality and quantum mutual-information bounds:
    from `|SA - SB| ≤ SAB` and subadditivity `SAB ≤ SA + SB`, quantum mutual
    information `I = SA + SB - SAB` satisfies `0 ≤ I` and `I ≤ 2 * min SA SB`! -/
theorem araki_lieb_mutual_information_bounds {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (SA SB SAB : K)
    (hal : |SA - SB| ≤ SAB) (hsub : SAB ≤ SA + SB) :
    let I := SA + SB - SAB
    0 ≤ I ∧ I ≤ 2 * min SA SB := by
  intro I
  have hab := abs_le.mp hal
  refine ⟨by simp only [I]; linarith, ?_⟩
  simp only [I]
  rcases le_total SA SB with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith
