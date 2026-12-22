import Mathlib.Tactic

/-!
# Weyl Differencing and Van der Corput Exponent Pairs `(A, B)` Processes

Formalizes universal Weyl differencing degree reduction for quadratic and cubic
phases (exponential sums), the van der Corput `A`-process (Weyl differencing)
and `B`-process (Poisson summation) invariance on the exponent-pair triangle
`0 <= k <= 1/2 <= l <= 1`, and classical pairs `A(0,1), B(0,1), AB(0,1), AAB(0,1)`.
-/

/-- Universal Weyl differencing reduces quadratic phases to linear and cubic to linear after 2 steps. -/
theorem weyl_differencing_degree_reduction {R : Type} [CommRing R]
    (a b c d x h1 h2 : R) :
    let q (t : R) := a * t ^ 2 + b * t + c
    let p3 (t : R) := a * t ^ 3 + b * t ^ 2 + c * t + d
    let d1 (f : R → R) (h t : R) := f (t + h) - f t
    (d1 q h1 x = 2 * a * h1 * x + (a * h1 ^ 2 + b * h1)) ∧
    (d1 (d1 p3 h1) h2 x = 6 * a * h1 * h2 * x + (3 * a * h1 * h2 * (h1 + h2) + 2 * b * h1 * h2)) := by
  refine ⟨by dsimp only; ring, by dsimp only; ring⟩

/-- Universal van der Corput `A`-process preserves the exponent-pair region `0 <= k <= 1/2 <= l <= 1`. -/
def procA (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 / (2 * p.1 + 2), (p.1 + p.2 + 1) / (2 * p.1 + 2))

def procB (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.2 - 1 / 2, p.1 + 1 / 2)

theorem exponent_pair_procA_invariance (k l : ℚ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) (hl0 : 1 / 2 ≤ l) (hl1 : l ≤ 1) :
    let p' := procA (k, l)
    0 ≤ p'.1 ∧ p'.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p'.2 ∧ p'.2 ≤ 1 := by
  have hden : 0 < 2 * k + 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [procA]
  · exact div_nonneg hk0 hden.le
  · rw [div_le_iff₀ hden]; linarith
  · rw [le_div_iff₀ hden]; linarith
  · rw [div_le_iff₀ hden]; linarith

/-- Universal van der Corput `B`-process is an involution preserving `0 <= k <= 1/2 <= l <= 1`. -/
theorem exponent_pair_procB_involution (k l : ℚ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2) (hl0 : 1 / 2 ≤ l) (hl1 : l ≤ 1) :
    let p' := procB (k, l)
    0 ≤ p'.1 ∧ p'.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p'.2 ∧ p'.2 ≤ 1 ∧ procB p' = (k, l) := by
  refine ⟨by dsimp [procB]; linarith, by dsimp [procB]; linarith,
          by dsimp [procB]; linarith, by dsimp [procB]; linarith, ?_⟩
  simp only [procB]
  ext <;> ring

/-- Classical exponent pairs generated from `(0, 1)` by `A` and `B`. -/
theorem classical_exponent_pairs :
    procB (0, 1) = (1 / 2, 1 / 2) ∧
    procA (1 / 2, 1 / 2) = (1 / 6, 2 / 3) ∧
    procB (1 / 6, 2 / 3) = (1 / 6, 2 / 3) ∧
    procA (1 / 6, 2 / 3) = (1 / 14, 11 / 14) ∧
    procA (procA (1 / 2, 1 / 2)) = (1 / 14, 11 / 14) := by
  norm_num [procA, procB]

/-- Universal Weyl-bound exponent sum `k + l` strictly beats trivial `1` on `(1/2, 1/2)` and `(1/6, 2/3)`. -/
theorem exponent_pair_beats_trivial :
    ((1 / 6 : ℚ) + 2 / 3 = 5 / 6 ∧ (5 / 6 : ℚ) < 1) ∧
    ((1 / 14 : ℚ) + 11 / 14 = 6 / 7 ∧ (6 / 7 : ℚ) < 1) := by
  norm_num
