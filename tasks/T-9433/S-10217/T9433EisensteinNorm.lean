import Mathlib.Tactic

namespace ECDLP.R970J0

/-- Eisenstein norm on ℤ^2 corresponding to N(a + b*ω) = (a + b*ω)(a + b*ω^2) = a^2 - a*b + b^2. -/
def eisNorm (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

/-- Multiplicativity of the Eisenstein norm over any CommRing R. -/
theorem eisNorm_mul_commRing {R : Type*} [CommRing R] (a b c d : R) :
    (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
      (a * d + b * c - b * d) ^ 2 =
    (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) := by
  ring

/-- Multiplicativity of the integer Eisenstein norm N(ac - bd, ad + bc - bd) = N(a, b) * N(c, d). -/
theorem eisNorm_mul (a b c d : ℤ) :
    eisNorm (a * c - b * d) (a * d + b * c - b * d) = eisNorm a b * eisNorm c d := by
  unfold eisNorm
  ring

/-- Completing-the-square identity: 4 * N(a, b) = (2*a - b)^2 + 3 * b^2. -/
theorem four_mul_eisNorm_eq (a b : ℤ) :
    4 * eisNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  unfold eisNorm
  ring

/-- Symmetric completing-the-square identity: 4 * N(a, b) = (2*b - a)^2 + 3 * a^2. -/
theorem four_mul_eisNorm_eq_symm (a b : ℤ) :
    4 * eisNorm a b = (2 * b - a) ^ 2 + 3 * a ^ 2 := by
  unfold eisNorm
  ring

/-- Non-negativity of the Eisenstein norm: 0 ≤ N(a, b) for all a, b ∈ ℤ. -/
theorem eisNorm_nonneg (a b : ℤ) : 0 ≤ eisNorm a b := by
  have h4 : 0 ≤ 4 * eisNorm a b := by
    rw [four_mul_eisNorm_eq]
    nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  linarith

/-- Reduction contract ECDLP.R970J0.H1: for all a, b, c, d ∈ ℤ,
N(ac - bd, ad + bc - bd) = N(a, b) * N(c, d) and 0 ≤ N(a, b). -/
theorem H1 (a b c d : ℤ) :
    eisNorm (a * c - b * d) (a * d + b * c - b * d) = eisNorm a b * eisNorm c d ∧
    0 ≤ eisNorm a b :=
  ⟨eisNorm_mul a b c d, eisNorm_nonneg a b⟩

/-- Explicit unfolded form of ECDLP.R970J0.H1. -/
theorem H1_explicit (a b c d : ℤ) :
    (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
      (a * d + b * c - b * d) ^ 2 =
    (a ^ 2 - a * b + b ^ 2) * (c ^ 2 - c * d + d ^ 2) ∧
    0 ≤ a ^ 2 - a * b + b ^ 2 :=
  H1 a b c d

/-- Positive definiteness of the Eisenstein norm: N(a, b) = 0 ↔ a = 0 ∧ b = 0. -/
theorem eisNorm_eq_zero_iff (a b : ℤ) :
    eisNorm a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by
      rw [← four_mul_eisNorm_eq, h0]
      ring
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have hb : b = 0 := sq_eq_zero_iff.mp hb2
    have ha : a = 0 := by
      rw [hb] at h4
      nlinarith
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    unfold eisNorm
    ring

/-- Sharp coordinate bounds: 3 * a^2 ≤ 4 * N(a, b) and 3 * b^2 ≤ 4 * N(a, b). -/
theorem eisNorm_coord_bounds (a b : ℤ) :
    3 * a ^ 2 ≤ 4 * eisNorm a b ∧ 3 * b ^ 2 ≤ 4 * eisNorm a b := by
  constructor
  · rw [four_mul_eisNorm_eq_symm]
    nlinarith [sq_nonneg (2 * b - a)]
  · rw [four_mul_eisNorm_eq]
    nlinarith [sq_nonneg (2 * a - b)]

/-- Exact 6-unit classification in ℤ[ω] (the order-6 automorphism group G_6 = Aut(E_b)):
N(a, b) = 1 iff (a, b) ∈ {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}. -/
theorem eisNorm_eq_one_iff (a b : ℤ) :
    eisNorm a b = 1 ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
      (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  constructor
  · intro h1
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by
      rw [← four_mul_eisNorm_eq, h1]
      ring
    have hb_le : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
    have hb_hi : b ≤ 1 := by by_contra h; nlinarith
    have hb_lo : -1 ≤ b := by by_contra h; nlinarith
    have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have hfac : (2 * a) * (2 * a + 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with ha | ha
      · have : a = 0 := by omega
        subst this
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · have : a = -1 := by omega
        subst this
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · have hfac : (a - 1) * (a + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with ha | ha
      · have : a = 1 := by omega
        subst this
        exact Or.inl ⟨rfl, rfl⟩
      · have : a = -1 := by omega
        subst this
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hfac : (2 * a - 2) * (2 * a) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with ha | ha
      · have : a = 1 := by omega
        subst this
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · have : a = 0 := by omega
        subst this
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      (unfold eisNorm; ring)

/-- Conjugation invariance: N(a - b, -b) = N(a, b) (since conj(a + b*ω) = (a - b) - b*ω). -/
theorem eisNorm_conj (a b : ℤ) :
    eisNorm (a - b) (-b) = eisNorm a b := by
  unfold eisNorm
  ring

/-- Unit-action invariance under multiplication by -ω: N(b, b - a) = N(a, b) and
under multiplication by ω: N(-b, a - b) = N(a, b). -/
theorem eisNorm_unit_invariance (a b : ℤ) :
    eisNorm b (b - a) = eisNorm a b ∧
    eisNorm (-b) (a - b) = eisNorm a b ∧
    eisNorm (-a) (-b) = eisNorm a b := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold eisNorm; ring)

/-- Parallelogram law for the Eisenstein norm:
N(a + c, b + d) + N(a - c, b - d) = 2 * (N(a, b) + N(c, d)). -/
theorem eisNorm_parallelogram (a b c d : ℤ) :
    eisNorm (a + c) (b + d) + eisNorm (a - c) (b - d) =
      2 * (eisNorm a b + eisNorm c d) := by
  unfold eisNorm
  ring

end ECDLP.R970J0
