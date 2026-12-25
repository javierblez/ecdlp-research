import Mathlib.Tactic

namespace ECDLP.R1069

/-- Short-Weierstrass coefficient a = (3 - A^2) / (3 B^2) associated to Montgomery (A, B). -/
def montToSW_a {F : Type*} [Field F] (A B : F) : F :=
  (3 - A ^ 2) / (3 * B ^ 2)

/-- Short-Weierstrass coefficient b = (2 A^3 - 9 A) / (27 B^3) associated to Montgomery (A, B). -/
def montToSW_b {F : Type*} [Field F] (A B : F) : F :=
  (2 * A ^ 3 - 9 * A) / (27 * B ^ 3)

/-- Forward birational x-coordinate u/B + A/(3B). -/
def montToSW_x {F : Type*} [Field F] (A B u : F) : F :=
  u / B + A / (3 * B)

/-- Forward birational y-coordinate v/B. -/
def montToSW_y {F : Type*} [Field F] (B v : F) : F :=
  v / B

/-- Helper: (3 : F) ≠ 0 implies (27 : F) ≠ 0. -/
theorem twentyseven_ne_zero {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have h27 : (27 : F) = 3 ^ 3 := by norm_num
  rw [h27]
  exact pow_ne_zero 3 h3

/-- Reduction contract ECDLP.R1069.H1: for any field F with (3 : F) ≠ 0, B ≠ 0, and
B v^2 = u^3 + A u^2 + u, the birational map (x, y) = (u/B + A/(3B), v/B) satisfies
y^2 = x^3 + a x + b with a = (3 - A^2)/(3 B^2) and b = (2 A^3 - 9 A)/(27 B^3). -/
theorem H1 {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (A B u v : F)
    (hB : B ≠ 0) (hM : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u) :
    (v / B) ^ 2 =
      (u / B + A / (3 * B)) ^ 3 +
        ((3 - A ^ 2) / (3 * B ^ 2)) * (u / B + A / (3 * B)) +
        (2 * A ^ 3 - 9 * A) / (27 * B ^ 3) := by
  have h27 : (27 : F) ≠ 0 := twentyseven_ne_zero h3
  field_simp [h3, h27, hB]
  linear_combination 729 * hM

/-- Inverse birational map soundness: (u, v) = (B x - A/3, B y) maps short Weierstrass
y^2 = x^3 + a x + b back onto Montgomery B v^2 = u^3 + A u^2 + u. -/
theorem sw_to_mont_soundness {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (A B x y : F)
    (hB : B ≠ 0)
    (hSW : y ^ 2 = x ^ 3 + montToSW_a A B * x + montToSW_b A B) :
    B * (B * y) ^ 2 = (B * x - A / 3) ^ 3 + A * (B * x - A / 3) ^ 2 + (B * x - A / 3) := by
  unfold montToSW_a montToSW_b at hSW
  have h27 : (27 : F) ≠ 0 := twentyseven_ne_zero h3
  have hscaled : 27 * B ^ 3 * y ^ 2 =
      27 * B ^ 3 * (x ^ 3 + ((3 - A ^ 2) / (3 * B ^ 2)) * x + (2 * A ^ 3 - 9 * A) / (27 * B ^ 3)) :=
    congrArg (27 * B ^ 3 * ·) hSW
  field_simp [h3, h27, hB] at hscaled ⊢
  apply mul_left_cancel₀ h3
  linear_combination hscaled

/-- Exact two-sided bijection between (u/B + A/(3B), v/B) and (B x - A/3, B y). -/
theorem mont_sw_bijection {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) {A B : F}
    (hB : B ≠ 0) (u v x y : F) :
    (B * montToSW_x A B u - A / 3 = u ∧ B * montToSW_y B v = v) ∧
    (montToSW_x A B (B * x - A / 3) = x ∧ montToSW_y B (B * y) = y) := by
  unfold montToSW_x montToSW_y
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp [h3, hB]
    ring
  · exact mul_div_cancel₀ v hB
  · field_simp [h3, hB]
    ring
  · exact mul_div_cancel_left₀ y hB

/-- Discriminant equivalence: 4 a^3 + 27 b^2 = (4 - A^2) / B^6, proving E_SW is
nonsingular iff A^2 ≠ 4 (matching the Montgomery nonsingularity condition B(A^2 - 4) ≠ 0). -/
theorem mont_sw_discriminant {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) {A B : F}
    (hB : B ≠ 0) :
    4 * montToSW_a A B ^ 3 + 27 * montToSW_b A B ^ 2 = (4 - A ^ 2) / B ^ 6 := by
  unfold montToSW_a montToSW_b
  have h27 : (27 : F) ≠ 0 := twentyseven_ne_zero h3
  field_simp [h3, h27, hB]
  ring

/-- Exact j-invariant equivalence: j(E_SW) = 256 (A^2 - 3)^3 / (A^2 - 4) whenever A^2 ≠ 4. -/
theorem mont_sw_j_invariant {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) {A B : F}
    (hB : B ≠ 0) (hA : A ^ 2 - 4 ≠ 0) :
    1728 * (4 * montToSW_a A B ^ 3) / (4 * montToSW_a A B ^ 3 + 27 * montToSW_b A B ^ 2) =
      256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4) := by
  rw [mont_sw_discriminant h3 hB]
  unfold montToSW_a
  have h4m : 4 - A ^ 2 ≠ 0 := by
    intro h
    apply hA
    linear_combination -h
  have hden : (4 - A ^ 2) / B ^ 6 ≠ 0 := div_ne_zero h4m (pow_ne_zero 6 hB)
  field_simp [h3, hB, hA, h4m, hden]
  ring

/-- Negation equivariance and 2-torsion point mapping (0, 0) ↦ (A/(3B), 0). -/
theorem mont_sw_neg_and_two_torsion {F : Type*} [Field F] (A B v : F) :
    montToSW_y B (-v) = -montToSW_y B v ∧
    montToSW_x A B 0 = A / (3 * B) ∧
    montToSW_y B 0 = 0 := by
  unfold montToSW_x montToSW_y
  exact ⟨by ring, by ring, by ring⟩

/-- Chord-addition group homomorphism preservation: Montgomery chord addition maps
identically to short-Weierstrass chord addition with the same slope lam. -/
theorem mont_sw_preserves_chord {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    {A B u₁ v₁ u₂ v₂ lam u₃ v₃ : F} (hB : B ≠ 0)
    (hchord : lam * (u₂ - u₁) = v₂ - v₁)
    (hu3 : u₃ = B * lam ^ 2 - A - u₁ - u₂)
    (hv3 : v₃ = lam * (u₁ - u₃) - v₁) :
    lam * (montToSW_x A B u₂ - montToSW_x A B u₁) =
      montToSW_y B v₂ - montToSW_y B v₁ ∧
    montToSW_x A B u₃ = lam ^ 2 - montToSW_x A B u₁ - montToSW_x A B u₂ ∧
    montToSW_y B v₃ = lam * (montToSW_x A B u₁ - montToSW_x A B u₃) - montToSW_y B v₁ := by
  unfold montToSW_x montToSW_y
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h3, hB]
    linear_combination 3 * hchord
  · field_simp [h3, hB]
    linear_combination 3 * hu3
  · field_simp [h3, hB]
    linear_combination 3 * hv3

/-- Tangent-doubling slope preservation between Montgomery and short-Weierstrass models. -/
theorem mont_sw_preserves_tangent {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    {A B u₁ v₁ lam : F} (hB : B ≠ 0)
    (htan : 2 * B * lam * v₁ = 3 * u₁ ^ 2 + 2 * A * u₁ + 1) :
    2 * lam * montToSW_y B v₁ = 3 * montToSW_x A B u₁ ^ 2 + montToSW_a A B := by
  unfold montToSW_x montToSW_y montToSW_a
  field_simp [h3, hB]
  linear_combination 3 * htan

end ECDLP.R1069
