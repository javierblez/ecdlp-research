import Mathlib

namespace ECDLP.R355J0

section Synthesis

variable {F : Type*} [Field F]

/-- Simplified SWU first candidate `x₁ = -(B/A)(1 + 1/(t²+t))`. -/
def swuX1 (A B t : F) : F :=
  -(B / A) * (1 + 1 / (t ^ 2 + t))

/-- Simplified SWU second candidate `x₂ = t x₁`. -/
def swuX2 (A B t : F) : F :=
  t * swuX1 A B t

/-- Cubic map `g(x) = x³ + A x + B` of the isogenous Weierstrass curve. -/
def swuG (A B x : F) : F :=
  x ^ 3 + A * x + B

/-- A rational curve map (such as the RFC 9380 isogeny map) preserving
point membership from `y² = x³ + A x + B` to `Y² = X³ + C X + D`. -/
structure CurveIsogeny (A B C D : F) where
  mapX : F → F → F
  mapY : F → F → F
  preserves : ∀ x y : F, y ^ 2 = swuG A B x →
    (mapY x y) ^ 2 = (mapX x y) ^ 3 + C * (mapX x y) + D

/-- Cubic scaling identity from T-7454: `g(x₂) = t³ g(x₁)`. -/
theorem H1 (A B t : F) (hA : A ≠ 0) (hden : t ^ 2 + t ≠ 0) :
    swuG A B (swuX2 A B t) = t ^ 3 * swuG A B (swuX1 A B t) := by
  have hfac : t * (t + 1) ≠ 0 := by
    simpa [mul_add, pow_two] using hden
  have ht0 : t ≠ 0 := left_ne_zero_of_mul hfac
  have ht1 : t + 1 ≠ 0 := right_ne_zero_of_mul hfac
  have hx : swuX1 A B t = -(B * (t ^ 2 + t + 1)) / (A * (t ^ 2 + t)) := by
    unfold swuX1
    field_simp [hA, ht0, ht1]
  unfold swuG swuX2
  rw [hx]
  field_simp [hA, ht0, ht1]
  ring

/-- Non-square coverage from T-7455. -/
theorem H2 [Fintype F] [DecidableEq F]
    (Z u g1 g2 : F) (hZ0 : Z ≠ 0) (hu : u ≠ 0) (hg1 : g1 ≠ 0)
    (hZns : ¬ IsSquare Z)
    (hg2 : g2 = (Z * u ^ 2) ^ 3 * g1) :
    g1 * g2 = Z * (Z * u ^ 3 * g1) ^ 2 ∧
    ¬ IsSquare (g1 * g2) ∧
    (IsSquare g1 ↔ ¬ IsSquare g2) := by
  have hchar : ringChar F ≠ 2 := by
    intro hc
    exact hZns (FiniteField.isSquare_of_char_two hc Z)
  have hid : g1 * g2 = Z * (Z * u ^ 3 * g1) ^ 2 := by
    rw [hg2]
    ring
  have hs0 : Z * u ^ 3 * g1 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hZ0 (pow_ne_zero 3 hu)) hg1
  have hprod_ns : ¬ IsSquare (g1 * g2) := by
    intro hs
    rw [hid, pow_two] at hs
    have hsq : IsSquare ((Z * u ^ 3 * g1) * (Z * u ^ 3 * g1)) :=
      ⟨Z * u ^ 3 * g1, rfl⟩
    have hnonzero : (Z * u ^ 3 * g1) * (Z * u ^ 3 * g1) ≠ 0 :=
      mul_ne_zero hs0 hs0
    exact hZns (IsSquare.of_mul_right hnonzero hs hsq)
  have h_exact : IsSquare g1 ↔ ¬ IsSquare g2 := by
    constructor
    · intro hg1_sq hg2_sq
      exact hprod_ns (IsSquare.mul hg1_sq hg2_sq)
    · intro hg2_ns
      have hqprod : quadraticChar F (g1 * g2) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hprod_ns
      have hqg2 : quadraticChar F g2 = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hg2_ns
      rw [map_mul, hqg2] at hqprod
      have hqg1 : quadraticChar F g1 = 1 := by omega
      exact (quadraticChar_one_iff_isSquare hg1).mp hqg1
  exact ⟨hid, hprod_ns, h_exact⟩

/-- `ECDLP.R355J0.H3`: synthesis of the Simplified SWU cubic scaling
identity, non-square branch dichotomoy, and existence of a curve point on
one of the two simplified-SWU candidates (the point to which the rational
isogeny map is then applied). -/
theorem H3 [Fintype F] [DecidableEq F]
    (A B Z u g1 g2 : F) (hA : A ≠ 0)
    (hZ0 : Z ≠ 0) (hu : u ≠ 0) (hg1 : g1 ≠ 0)
    (hden : (Z * u ^ 2) ^ 2 + (Z * u ^ 2) ≠ 0)
    (hZns : ¬ IsSquare Z)
    (hg1def : g1 = swuG A B (swuX1 A B (Z * u ^ 2)))
    (hg2def : g2 = (Z * u ^ 2) ^ 3 * g1) :
    swuG A B (swuX2 A B (Z * u ^ 2)) =
      (Z * u ^ 2) ^ 3 * swuG A B (swuX1 A B (Z * u ^ 2)) ∧
    g1 * g2 = Z * (Z * u ^ 3 * g1) ^ 2 ∧
    ¬ IsSquare (g1 * g2) ∧
    (IsSquare g1 ↔ ¬ IsSquare g2) ∧
    (∃ x y : F, y ^ 2 = swuG A B x ∧
      (x = swuX1 A B (Z * u ^ 2) ∨ x = swuX2 A B (Z * u ^ 2))) ∧
    (∀ (C D : F) (φ : CurveIsogeny (F := F) A B C D),
      ∃ x y : F, y ^ 2 = swuG A B x ∧
        (φ.mapY x y) ^ 2 =
          (φ.mapX x y) ^ 3 + C * (φ.mapX x y) + D) := by
  have hscale := H1 (F := F) A B (Z * u ^ 2) hA hden
  have hcov := H2 (F := F) Z u g1 g2 hZ0 hu hg1 hZns hg2def
  have hexact := hcov.2.2
  have hlanding : ∃ x y : F, y ^ 2 = swuG A B x ∧
      (x = swuX1 A B (Z * u ^ 2) ∨ x = swuX2 A B (Z * u ^ 2)) := by
    by_cases hg1sq : IsSquare g1
    · rcases hg1sq with ⟨y, hy⟩
      refine ⟨swuX1 A B (Z * u ^ 2), y, ?_, Or.inl rfl⟩
      calc y ^ 2 = y * y := by ring
        _ = g1 := hy.symm
        _ = swuG A B (swuX1 A B (Z * u ^ 2)) := hg1def
    · have hg2sq : IsSquare g2 := by
        by_cases h : IsSquare g2
        · exact h
        · have h1 : IsSquare g1 := hexact.mpr h
          exact absurd h1 hg1sq
      rcases hg2sq with ⟨y, hy⟩
      refine ⟨swuX2 A B (Z * u ^ 2), y, ?_, Or.inr rfl⟩
      calc y ^ 2 = y * y := by ring
        _ = g2 := hy.symm
        _ = (Z * u ^ 2) ^ 3 * g1 := hg2def
        _ = (Z * u ^ 2) ^ 3 * swuG A B (swuX1 A B (Z * u ^ 2)) := by rw [hg1def]
        _ = swuG A B (swuX2 A B (Z * u ^ 2)) := hscale.symm
  have hcompose : ∀ (C D : F) (φ : CurveIsogeny (F := F) A B C D),
      ∃ x y : F, y ^ 2 = swuG A B x ∧
        (φ.mapY x y) ^ 2 =
          (φ.mapX x y) ^ 3 + C * (φ.mapX x y) + D := by
    intro C D φ
    rcases hlanding with ⟨x, y, hxy, _⟩
    exact ⟨x, y, hxy, φ.preserves x y hxy⟩
  exact ⟨hscale, hcov.1, hcov.2.1, hexact, hlanding, hcompose⟩

/-- `ECDLP.R355J0.main`: packaged synthesis of H1, H2, and the H3
point-existence result. -/
theorem main [Fintype F] [DecidableEq F]
    (A B Z u g1 g2 : F) (hA : A ≠ 0)
    (hZ0 : Z ≠ 0) (hu : u ≠ 0) (hg1 : g1 ≠ 0)
    (hden : (Z * u ^ 2) ^ 2 + (Z * u ^ 2) ≠ 0)
    (hZns : ¬ IsSquare Z)
    (hg1def : g1 = swuG A B (swuX1 A B (Z * u ^ 2)))
    (hg2def : g2 = (Z * u ^ 2) ^ 3 * g1) :
    swuG A B (swuX2 A B (Z * u ^ 2)) =
      (Z * u ^ 2) ^ 3 * swuG A B (swuX1 A B (Z * u ^ 2)) ∧
    g1 * g2 = Z * (Z * u ^ 3 * g1) ^ 2 ∧
    ¬ IsSquare (g1 * g2) ∧
    (IsSquare g1 ↔ ¬ IsSquare g2) ∧
    (∃ x y : F, y ^ 2 = swuG A B x ∧
      (x = swuX1 A B (Z * u ^ 2) ∨ x = swuX2 A B (Z * u ^ 2))) ∧
    (∀ (C D : F) (φ : CurveIsogeny (F := F) A B C D),
      ∃ x y : F, y ^ 2 = swuG A B x ∧
        (φ.mapY x y) ^ 2 =
          (φ.mapX x y) ^ 3 + C * (φ.mapX x y) + D) := by
  exact H3 (F := F) A B Z u g1 g2 hA hZ0 hu hg1 hden hZns hg1def hg2def

end Synthesis

end ECDLP.R355J0
