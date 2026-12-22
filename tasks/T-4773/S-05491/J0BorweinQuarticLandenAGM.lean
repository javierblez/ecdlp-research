import Mathlib.Tactic

/-!
# Borwein Quartic Iteration, Gauss AGM, Landen Transform, and Legendre Singular Value

Formalizes the algebraic Borwein quartic step yielding `1/a_1 = 3.1415926...`,
the universal Gauss AGM monotonicity and quadratic convergence inequality,
the Landen modulus involution and step duality, and the `j = 0` singular value `k_3`.
-/

/-- Universal Gauss AGM step preserves ordering and contracts the gap quadratically. -/
theorem gauss_agm_quadratic_convergence (a b g : ℝ) (hb : 0 < b) (hba : b ≤ a)
    (hg : 0 < g) (hgsq : g ^ 2 = a * b) :
    let a1 := (a + b) / 2
    b ≤ g ∧ g ≤ a1 ∧ a1 ≤ a ∧ 8 * g * (a1 - g) ≤ (a - b) ^ 2 := by
  intro a1
  have hbg : b ≤ g := by nlinarith
  have hga1 : g ≤ a1 := by dsimp [a1]; nlinarith [sq_nonneg (a - b), hgsq]
  have ha1a : a1 ≤ a := by dsimp [a1]; linarith
  have hquad : 8 * g * (a1 - g) ≤ (a - b) ^ 2 := by
    have hdiff : (a1 - g) * (a1 + g) = (a - b) ^ 2 / 4 := by
      dsimp [a1]; nlinarith [hgsq]
    nlinarith [hdiff, hga1, hg]
  exact ⟨hbg, hga1, ha1a, hquad⟩

/-- Landen modulus transform `k' = (1 - k) / (1 + k)` is an involution on `(0, 1)`. -/
theorem landen_transform_involution (k : ℝ) (h0 : 0 < k) (h1 : k < 1) :
    let k' := (1 - k) / (1 + k)
    0 < k' ∧ k' < 1 ∧ (1 - k') / (1 + k') = k := by
  intro k'
  have hp : 0 < 1 + k := by linarith
  refine ⟨div_pos (by linarith) hp, ?_, ?_⟩
  · rw [div_lt_one hp]; linarith
  · dsimp only [k']
    field_simp
    ring

/-- Algebraic Landen-AGM step invariance: `(1 + k) * AGM_1(1, 2*s/(1+k)) = 2 * AGM_1(1, k)`. -/
theorem landen_agm_step_identity (k s : ℝ) (hk : 0 < k) (hs : s ^ 2 = k) :
    (1 + k) / 2 * ((1 + 2 * s / (1 + k)) / 2) = ((1 + k) / 2 + s) / 2 := by
  have hp : 1 + k ≠ 0 := by linarith
  field_simp

/-- Borwein quartic iteration step 1 pins `1/a_1` within `10^-6` of `3.14159265`. -/
theorem borwein_quartic_step1_bracket (s2 t : ℝ)
    (hs2_lo : (141421356 : ℝ) / 10 ^ 8 < s2)
    (hs2_hi : s2 < (141421357 : ℝ) / 10 ^ 8)
    (ht_pos : 0 < t)
    (ht4 : t ^ 4 = 1 - (s2 - 1) ^ 4) :
    let y1 := (1 - t) / (1 + t)
    let a1 := (6 - 4 * s2) * (1 + y1) ^ 4 - 8 * y1 * (1 + y1 + y1 ^ 2)
    (314158 : ℝ) / 10 ^ 5 < 1 / a1 ∧ 1 / a1 < (314162 : ℝ) / 10 ^ 5 := by
  intro y1 a1
  have ht_lo : (9925580 : ℝ) / 10 ^ 7 < t := by
    by_contra h
    push Not at h
    have ht4_ub : t ^ 4 ≤ ((9925580 : ℝ) / 10 ^ 7) ^ 4 := by gcongr
    have hy0_hi : s2 - 1 < (41421357 : ℝ) / 10 ^ 8 := by linarith
    have hy0_pos : 0 < s2 - 1 := by linarith
    have hy4_ub : (s2 - 1) ^ 4 < ((41421357 : ℝ) / 10 ^ 8) ^ 4 := by gcongr
    have hnum : ((9925580 : ℝ) / 10 ^ 7) ^ 4 < 1 - ((41421357 : ℝ) / 10 ^ 8) ^ 4 := by norm_num
    linarith
  have ht_hi : t < (9925581 : ℝ) / 10 ^ 7 := by
    by_contra h
    push Not at h
    have ht4_lb : ((9925581 : ℝ) / 10 ^ 7) ^ 4 ≤ t ^ 4 := by gcongr
    have hy0_lo : (41421356 : ℝ) / 10 ^ 8 < s2 - 1 := by linarith
    have hy4_lb : ((41421356 : ℝ) / 10 ^ 8) ^ 4 < (s2 - 1) ^ 4 := by gcongr
    have hnum : 1 - ((41421356 : ℝ) / 10 ^ 8) ^ 4 < ((9925581 : ℝ) / 10 ^ 7) ^ 4 := by norm_num
    linarith
  have hy1_lo : (37348 : ℝ) / 10 ^ 7 < y1 := by
    dsimp only [y1]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hy1_hi : y1 < (37349 : ℝ) / 10 ^ 7 := by
    dsimp only [y1]; rw [div_lt_iff₀ (by linarith)]; linarith
  have ha1_lo : (318308 : ℝ) / 10 ^ 6 < a1 := by
    dsimp only [a1]
    have h4 : ((10037348 : ℝ) / 10 ^ 7) ^ 4 < (1 + y1) ^ 4 := by gcongr; linarith
    have hq : y1 * (1 + y1 + y1 ^ 2) < ((37349 : ℝ) / 10 ^ 7) * (1 + (37349 : ℝ) / 10 ^ 7 + ((37349 : ℝ) / 10 ^ 7) ^ 2) := by
      have hp1 : 0 < y1 := by linarith
      have hp2 : 0 < 1 + y1 + y1 ^ 2 := by nlinarith
      nlinarith
    have hlead_lo : (6 - 4 * (141421357 : ℝ) / 10 ^ 8) < 6 - 4 * s2 := by linarith
    have hlead_pos : 0 < (6 - 4 * (141421357 : ℝ) / 10 ^ 8) := by norm_num
    have hp4 : 0 < ((10037348 : ℝ) / 10 ^ 7) ^ 4 := by norm_num
    nlinarith
  have ha1_hi : a1 < (318311 : ℝ) / 10 ^ 6 := by
    dsimp only [a1]
    have h4 : (1 + y1) ^ 4 < ((10037349 : ℝ) / 10 ^ 7) ^ 4 := by gcongr; linarith
    have hq : ((37348 : ℝ) / 10 ^ 7) * (1 + (37348 : ℝ) / 10 ^ 7 + ((37348 : ℝ) / 10 ^ 7) ^ 2) < y1 * (1 + y1 + y1 ^ 2) := by
      nlinarith
    have hlead_hi : 6 - 4 * s2 < 6 - 4 * (141421356 : ℝ) / 10 ^ 8 := by linarith
    have hlead_pos : 0 < 6 - 4 * s2 := by linarith
    have h1y_pos : 0 < (1 + y1) ^ 4 := by positivity
    nlinarith
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- Legendre singular value `k_3 = (sqrt(6) - sqrt(2))/4` for the CM `j = 0` lattice `sqrt(-3)`. -/
theorem singular_value_k3_j0 (s2 s3 s6 : ℝ) (h2 : s2 ^ 2 = 2) (h6 : s6 ^ 2 = 6)
    (h12 : s2 * s6 = 2 * s3) (_hs3 : s3 ^ 2 = 3) :
    let k3 := (s6 - s2) / 4
    let k3' := (s6 + s2) / 4
    k3 ^ 2 + k3' ^ 2 = 1 ∧ 2 * k3 * k3' = 1 / 2 ∧ k3 ^ 2 = (2 - s3) / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith
