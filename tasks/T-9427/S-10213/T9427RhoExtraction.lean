import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace ECDLP.RhoExtraction

variable {E : Type*} [AddCommGroup E]

/-- Order-r bridge: for P of additive order r, k • P = 0 iff (k : ZMod r) = 0. -/
theorem zsmul_eq_zero_iff_zmod {r : ℕ} {P : E} (hP : addOrderOf P = r) (k : ℤ) :
    k • P = 0 ↔ (k : ZMod r) = 0 := by
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hP, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Equality of integer scalar multiples of P reduces exactly to congruence in ZMod r. -/
theorem zsmul_eq_iff_zmod {r : ℕ} {P : E} (hP : addOrderOf P = r) (k₁ k₂ : ℤ) :
    k₁ • P = k₂ • P ↔ (k₁ : ZMod r) = (k₂ : ZMod r) := by
  have hsub : k₁ • P - k₂ • P = (k₁ - k₂) • P := by
    rw [sub_zsmul]
    abel
  rw [← sub_eq_zero, hsub, zsmul_eq_zero_iff_zmod hP, Int.cast_sub, sub_eq_zero]

/-- Canonical Nat reconstruction: if Q = n • P and (m : ZMod r) = (n : ZMod r), then Q = m.val • P. -/
theorem zmod_val_smul_eq {r : ℕ} [NeZero r] {P Q : E} {n : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P) (m : ZMod r) (hm : m = (n : ZMod r)) :
    Q = m.val • P := by
  rw [hQ]
  have hcast : ((m.val : ℤ) : ZMod r) = (n : ZMod r) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hm]
  have hEq : (n : ℤ) • P = (m.val : ℤ) • P :=
    (zsmul_eq_iff_zmod hP n (m.val : ℤ)).mpr hcast.symm
  rw [hEq, natCast_zsmul]

/-- Unified scaled-collision congruence: if a₁•P + b₁•Q = μ•(a₂•P + b₂•Q) with Q = n•P,
then (b₁ - μ*b₂) * n = μ*a₂ - a₁ in ZMod r. -/
theorem scaled_collision_congruence {r : ℕ} {P Q : E} {n a₁ b₁ a₂ b₂ μ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P)
    (hcol : a₁ • P + b₁ • Q = μ • (a₂ • P + b₂ • Q)) :
    ((b₁ : ZMod r) - (μ : ZMod r) * (b₂ : ZMod r)) * (n : ZMod r) =
      (μ : ZMod r) * (a₂ : ZMod r) - (a₁ : ZMod r) := by
  have hcomb : (a₁ + b₁ * n) • P = (μ * a₂ + μ * b₂ * n) • P := by
    have hL : a₁ • P + b₁ • Q = (a₁ + b₁ * n) • P := by
      rw [hQ, add_zsmul, mul_zsmul]
    have hR : μ • (a₂ • P + b₂ • Q) = (μ * a₂ + μ * b₂ * n) • P := by
      rw [hQ, smul_add, smul_smul, smul_smul, smul_smul, ← add_zsmul, mul_assoc]
    rw [← hL, ← hR, hcol]
  have hz : ((a₁ + b₁ * n : ℤ) : ZMod r) = ((μ * a₂ + μ * b₂ * n : ℤ) : ZMod r) :=
    (zsmul_eq_iff_zmod hP _ _).mp hcomb
  push_cast at hz
  linear_combination hz

/-- Unified scaled-collision unique extraction over the field ZMod r (for prime r). -/
theorem scaled_collision_extract {r : ℕ} [Fact (Nat.Prime r)] {P Q : E} {n a₁ b₁ a₂ b₂ μ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P)
    (hcol : a₁ • P + b₁ • Q = μ • (a₂ • P + b₂ • Q))
    (hden : (b₁ : ZMod r) - (μ : ZMod r) * (b₂ : ZMod r) ≠ 0) :
    (n : ZMod r) =
      ((μ : ZMod r) * (a₂ : ZMod r) - (a₁ : ZMod r)) /
        ((b₁ : ZMod r) - (μ : ZMod r) * (b₂ : ZMod r)) := by
  have hcong := scaled_collision_congruence hP hQ hcol
  rw [eq_div_iff hden, mul_comm]
  exact hcong

/-- Forward degenerate-collision implication (unconditional): if b₁ ≡ μ*b₂ (mod r) on a
scaled collision, then a₁ ≡ μ*a₂ (mod r). -/
theorem scaled_collision_degenerate_fwd {r : ℕ} {P Q : E} {n a₁ b₁ a₂ b₂ μ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P)
    (hcol : a₁ • P + b₁ • Q = μ • (a₂ • P + b₂ • Q))
    (hb : (b₁ : ZMod r) = (μ : ZMod r) * (b₂ : ZMod r)) :
    (a₁ : ZMod r) = (μ : ZMod r) * (a₂ : ZMod r) := by
  have hcong := scaled_collision_congruence hP hQ hcol
  rw [hb, sub_self, zero_mul] at hcong
  exact (sub_eq_zero.mp hcong.symm).symm

/-- Exact degenerate-collision equivalence for Q ≠ 0 (prime r): on a scaled collision,
b₁ ≡ μ*b₂ (mod r) iff a₁ ≡ μ*a₂ (mod r). -/
theorem scaled_collision_degenerate_iff {r : ℕ} [Fact (Nat.Prime r)] {P Q : E} {n a₁ b₁ a₂ b₂ μ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P) (hQ_ne : Q ≠ 0)
    (hcol : a₁ • P + b₁ • Q = μ • (a₂ • P + b₂ • Q)) :
    (b₁ : ZMod r) = (μ : ZMod r) * (b₂ : ZMod r) ↔
      (a₁ : ZMod r) = (μ : ZMod r) * (a₂ : ZMod r) := by
  constructor
  · exact scaled_collision_degenerate_fwd hP hQ hcol
  · intro ha
    have hcong := scaled_collision_congruence hP hQ hcol
    rw [ha, sub_self] at hcong
    have hn_ne : (n : ZMod r) ≠ 0 := by
      intro hn0
      apply hQ_ne
      rw [hQ]
      exact (zsmul_eq_zero_iff_zmod hP n).mpr hn0
    have hsub : (b₁ : ZMod r) - (μ : ZMod r) * (b₂ : ZMod r) = 0 :=
      (mul_eq_zero.mp hcong).resolve_right hn_ne
    exact sub_eq_zero.mp hsub

/-! ### 1. Standard Pollard-rho Collision Extraction -/

/-- Standard Pollard-rho collision congruence: a₁•P + b₁•Q = a₂•P + b₂•Q implies
(b₁ - b₂) * n = a₂ - a₁ in ZMod r. -/
theorem standard_collision_congruence {r : ℕ} {P Q : E} {n a₁ b₁ a₂ b₂ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P)
    (hcol : a₁ • P + b₁ • Q = a₂ • P + b₂ • Q) :
    ((b₁ : ZMod r) - (b₂ : ZMod r)) * (n : ZMod r) = (a₂ : ZMod r) - (a₁ : ZMod r) := by
  have h := scaled_collision_congruence hP hQ (μ := 1) (by simpa using hcol)
  simpa using h

/-- Standard Pollard-rho unique dlog extraction: if b₁ ≠ b₂ in ZMod r, then
(n : ZMod r) = (a₂ - a₁) / (b₁ - b₂) and Q = ((a₂ - a₁) / (b₁ - b₂)).val • P. -/
theorem standard_collision_extract {r : ℕ} [Fact (Nat.Prime r)] {P Q : E} {n a₁ b₁ a₂ b₂ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P)
    (hcol : a₁ • P + b₁ • Q = a₂ • P + b₂ • Q)
    (hb : (b₁ : ZMod r) ≠ (b₂ : ZMod r)) :
    (n : ZMod r) = ((a₂ : ZMod r) - (a₁ : ZMod r)) / ((b₁ : ZMod r) - (b₂ : ZMod r)) ∧
    Q = (((a₂ : ZMod r) - (a₁ : ZMod r)) / ((b₁ : ZMod r) - (b₂ : ZMod r))).val • P := by
  have hden : (b₁ : ZMod r) - (1 : ℤ) * (b₂ : ZMod r) ≠ 0 := by
    simpa [sub_ne_zero] using hb
  have hext := scaled_collision_extract hP hQ (μ := 1) (by simpa using hcol) hden
  have hnorm : (n : ZMod r) = ((a₂ : ZMod r) - (a₁ : ZMod r)) / ((b₁ : ZMod r) - (b₂ : ZMod r)) := by
    simpa using hext
  exact ⟨hnorm, zmod_val_smul_eq hP hQ _ hnorm.symm⟩

/-- Exact degenerate-collision equivalence for standard Pollard rho (Q ≠ 0):
on a collision, (b₁ : ZMod r) = (b₂ : ZMod r) ↔ (a₁ : ZMod r) = (a₂ : ZMod r). -/
theorem standard_collision_degenerate_iff {r : ℕ} [Fact (Nat.Prime r)] {P Q : E} {n a₁ b₁ a₂ b₂ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P) (hQ_ne : Q ≠ 0)
    (hcol : a₁ • P + b₁ • Q = a₂ • P + b₂ • Q) :
    (b₁ : ZMod r) = (b₂ : ZMod r) ↔ (a₁ : ZMod r) = (a₂ : ZMod r) := by
  have h := scaled_collision_degenerate_iff hP hQ hQ_ne (μ := 1) (by simpa using hcol)
  simpa using h

/-- Sharpness witness: when Q = 0 (n = 0), a₁ = a₂ (mod r) does NOT force b₁ = b₂ (mod r). -/
theorem degenerate_backward_requires_Q_ne_zero {r : ℕ} [Fact (Nat.Prime r)] {P : E} :
    (0 : ℤ) • P + (1 : ℤ) • (0 : E) = (0 : ℤ) • P + (0 : ℤ) • (0 : E) ∧
    ((0 : ℤ) : ZMod r) = ((0 : ℤ) : ZMod r) ∧
    ((1 : ℤ) : ZMod r) ≠ ((0 : ℤ) : ZMod r) := by
  refine ⟨by simp, rfl, ?_⟩
  simp

/-! ### 2. Negation-Map (G_2) Equivalence-Class Collision Extraction -/

/-- G_2 negation collision congruence: a₁•P + b₁•Q = -(a₂•P + b₂•Q) implies
(b₁ + b₂) * n = -(a₁ + a₂) in ZMod r. -/
theorem g2_collision_congruence {r : ℕ} {P Q : E} {n a₁ b₁ a₂ b₂ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P)
    (hcol : a₁ • P + b₁ • Q = -(a₂ • P + b₂ • Q)) :
    ((b₁ : ZMod r) + (b₂ : ZMod r)) * (n : ZMod r) = -((a₁ : ZMod r) + (a₂ : ZMod r)) := by
  have hcol' : a₁ • P + b₁ • Q = (-1 : ℤ) • (a₂ • P + b₂ • Q) := by
    rw [neg_one_zsmul]
    exact hcol
  have h := scaled_collision_congruence hP hQ (μ := -1) hcol'
  have hL : (b₁ : ZMod r) - ((-1 : ℤ) : ZMod r) * (b₂ : ZMod r) = (b₁ : ZMod r) + (b₂ : ZMod r) := by
    push_cast; ring
  have hR : ((-1 : ℤ) : ZMod r) * (a₂ : ZMod r) - (a₁ : ZMod r) = -((a₁ : ZMod r) + (a₂ : ZMod r)) := by
    push_cast; ring
  rw [hL, hR] at h
  exact h

/-- G_2 negation collision unique extraction: if b₁ + b₂ ≠ 0 in ZMod r, then
(n : ZMod r) = -(a₁ + a₂) / (b₁ + b₂) and Q = (-(a₁ + a₂) / (b₁ + b₂)).val • P. -/
theorem g2_collision_extract {r : ℕ} [Fact (Nat.Prime r)] {P Q : E} {n a₁ b₁ a₂ b₂ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P)
    (hcol : a₁ • P + b₁ • Q = -(a₂ • P + b₂ • Q))
    (hb : (b₁ : ZMod r) + (b₂ : ZMod r) ≠ 0) :
    (n : ZMod r) = -((a₁ : ZMod r) + (a₂ : ZMod r)) / ((b₁ : ZMod r) + (b₂ : ZMod r)) ∧
    Q = (-((a₁ : ZMod r) + (a₂ : ZMod r)) / ((b₁ : ZMod r) + (b₂ : ZMod r))).val • P := by
  have hcong := g2_collision_congruence hP hQ hcol
  have hnorm : (n : ZMod r) = -((a₁ : ZMod r) + (a₂ : ZMod r)) / ((b₁ : ZMod r) + (b₂ : ZMod r)) := by
    rw [eq_div_iff hb, mul_comm]
    exact hcong
  exact ⟨hnorm, zmod_val_smul_eq hP hQ _ hnorm.symm⟩

/-- Exact degenerate-collision equivalence for G_2 negation collisions (Q ≠ 0). -/
theorem g2_collision_degenerate_iff {r : ℕ} [Fact (Nat.Prime r)] {P Q : E} {n a₁ b₁ a₂ b₂ : ℤ}
    (hP : addOrderOf P = r) (hQ : Q = n • P) (hQ_ne : Q ≠ 0)
    (hcol : a₁ • P + b₁ • Q = -(a₂ • P + b₂ • Q)) :
    (b₁ : ZMod r) + (b₂ : ZMod r) = 0 ↔ (a₁ : ZMod r) + (a₂ : ZMod r) = 0 := by
  have hcol' : a₁ • P + b₁ • Q = (-1 : ℤ) • (a₂ • P + b₂ • Q) := by
    rw [neg_one_zsmul]
    exact hcol
  have h := scaled_collision_degenerate_iff hP hQ hQ_ne (μ := -1) hcol'
  have h1 : ((b₁ : ZMod r) = ((-1 : ℤ) : ZMod r) * (b₂ : ZMod r)) ↔ (b₁ : ZMod r) + (b₂ : ZMod r) = 0 := by
    push_cast
    constructor <;> intro hx <;> linear_combination hx
  have h2 : ((a₁ : ZMod r) = ((-1 : ℤ) : ZMod r) * (a₂ : ZMod r)) ↔ (a₁ : ZMod r) + (a₂ : ZMod r) = 0 := by
    push_cast
    constructor <;> intro hx <;> linear_combination hx
  exact h1.symm.trans (h.trans h2)

/-! ### 3. Order-6 CM (G_6) Automorphism Equivalence-Class Collision Extraction -/

/-- Action of an iterated additive endomorphism φ^[s] on ⟨P⟩ when φ(P) = lam • P. -/
theorem phi_iter_zsmul (φ : E →+ E) {P : E} {lam : ℤ}
    (hφ : φ P = lam • P) (s : ℕ) (k : ℤ) :
    (φ^[s]) (k • P) = (lam ^ s * k) • P := by
  induction s generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, map_zsmul, hφ, smul_smul, ih]
    congr 1
    ring

/-- On ⟨P⟩ of order r, if lam^2 + lam + 1 = 0 in ZMod r then φ^[3] acts as the identity. -/
theorem phi_cube_on_subgroup {r : ℕ} (φ : E →+ E) {P : E} {lam : ℤ}
    (hP : addOrderOf P = r) (hφ : φ P = lam • P)
    (hlam : (lam : ZMod r) ^ 2 + (lam : ZMod r) + 1 = 0) (k : ℤ) :
    (φ^[3]) (k • P) = k • P := by
  rw [phi_iter_zsmul φ hφ 3 k, zsmul_eq_iff_zmod hP]
  have h3 : (lam : ZMod r) ^ 3 = 1 := by linear_combination ((lam : ZMod r) - 1) * hlam
  push_cast
  rw [h3, one_mul]

/-- Every G_6 orbit multiplier ε * lam^s (ε ∈ {±1}) is nonzero in ZMod r when lam^2 + lam + 1 = 0. -/
theorem g6_orbit_multiplier_ne_zero {r : ℕ} [Fact (Nat.Prime r)] {lam ε : ℤ} (s : ℕ)
    (hlam : (lam : ZMod r) ^ 2 + (lam : ZMod r) + 1 = 0)
    (hε : ε = 1 ∨ ε = -1) :
    (ε : ZMod r) * (lam : ZMod r) ^ s ≠ 0 := by
  have hlam_ne : (lam : ZMod r) ≠ 0 := by
    intro h0
    rw [h0] at hlam
    norm_num at hlam
  have hε_ne : (ε : ZMod r) ≠ 0 := by
    rcases hε with rfl | rfl
    · simp
    · simp
  exact mul_ne_zero hε_ne (pow_ne_zero s hlam_ne)

/-- G_6 CM-orbit collision congruence: if a₁•P + b₁•Q = ε • (φ^[s])(a₂•P + b₂•Q) with φ(P) = lam•P,
then (b₁ - ε*lam^s*b₂) * n = ε*lam^s*a₂ - a₁ in ZMod r. -/
theorem g6_collision_congruence {r : ℕ} (φ : E →+ E) {P Q : E} {n lam a₁ b₁ a₂ b₂ ε : ℤ} (s : ℕ)
    (hP : addOrderOf P = r) (hQ : Q = n • P) (hφ : φ P = lam • P)
    (hcol : a₁ • P + b₁ • Q = ε • (φ^[s]) (a₂ • P + b₂ • Q)) :
    ((b₁ : ZMod r) - (ε : ZMod r) * (lam : ZMod r) ^ s * (b₂ : ZMod r)) * (n : ZMod r) =
      (ε : ZMod r) * (lam : ZMod r) ^ s * (a₂ : ZMod r) - (a₁ : ZMod r) := by
  have hcol_scaled : a₁ • P + b₁ • Q = (ε * lam ^ s) • (a₂ • P + b₂ • Q) := by
    have hRHS : ε • (φ^[s]) (a₂ • P + b₂ • Q) = (ε * lam ^ s) • (a₂ • P + b₂ • Q) := by
      have harg : a₂ • P + b₂ • Q = (a₂ + b₂ * n) • P := by rw [hQ, add_zsmul, mul_zsmul]
      rw [harg, phi_iter_zsmul φ hφ s (a₂ + b₂ * n), smul_smul, smul_smul, mul_assoc]
    rw [hcol, hRHS]
  have h := scaled_collision_congruence hP hQ (μ := ε * lam ^ s) hcol_scaled
  simpa [Int.cast_mul, Int.cast_pow] using h

/-- G_6 CM-orbit unique extraction across all 6 orbit representatives (ε ∈ {±1}, s ∈ {0, 1, 2}):
when b₁ - ε*lam^s*b₂ ≠ 0 in ZMod r, recovers (n : ZMod r) and canonical Q = n_ext.val • P. -/
theorem g6_collision_extract {r : ℕ} [Fact (Nat.Prime r)] (φ : E →+ E)
    {P Q : E} {n lam a₁ b₁ a₂ b₂ ε : ℤ} (s : ℕ)
    (hP : addOrderOf P = r) (hQ : Q = n • P) (hφ : φ P = lam • P)
    (hcol : a₁ • P + b₁ • Q = ε • (φ^[s]) (a₂ • P + b₂ • Q))
    (hden : (b₁ : ZMod r) - (ε : ZMod r) * (lam : ZMod r) ^ s * (b₂ : ZMod r) ≠ 0) :
    (n : ZMod r) =
      ((ε : ZMod r) * (lam : ZMod r) ^ s * (a₂ : ZMod r) - (a₁ : ZMod r)) /
        ((b₁ : ZMod r) - (ε : ZMod r) * (lam : ZMod r) ^ s * (b₂ : ZMod r)) ∧
    Q = (((ε : ZMod r) * (lam : ZMod r) ^ s * (a₂ : ZMod r) - (a₁ : ZMod r)) /
          ((b₁ : ZMod r) - (ε : ZMod r) * (lam : ZMod r) ^ s * (b₂ : ZMod r))).val • P := by
  have hcong := g6_collision_congruence φ s hP hQ hφ hcol
  have hnorm :
      (n : ZMod r) =
        ((ε : ZMod r) * (lam : ZMod r) ^ s * (a₂ : ZMod r) - (a₁ : ZMod r)) /
          ((b₁ : ZMod r) - (ε : ZMod r) * (lam : ZMod r) ^ s * (b₂ : ZMod r)) := by
    rw [eq_div_iff hden, mul_comm]
    exact hcong
  exact ⟨hnorm, zmod_val_smul_eq hP hQ _ hnorm.symm⟩

/-- Exact degenerate-collision equivalence for G_6 CM-orbit collisions (Q ≠ 0). -/
theorem g6_collision_degenerate_iff {r : ℕ} [Fact (Nat.Prime r)] (φ : E →+ E)
    {P Q : E} {n lam a₁ b₁ a₂ b₂ ε : ℤ} (s : ℕ)
    (hP : addOrderOf P = r) (hQ : Q = n • P) (hQ_ne : Q ≠ 0) (hφ : φ P = lam • P)
    (hcol : a₁ • P + b₁ • Q = ε • (φ^[s]) (a₂ • P + b₂ • Q)) :
    (b₁ : ZMod r) = (ε : ZMod r) * (lam : ZMod r) ^ s * (b₂ : ZMod r) ↔
      (a₁ : ZMod r) = (ε : ZMod r) * (lam : ZMod r) ^ s * (a₂ : ZMod r) := by
  have hcol_scaled : a₁ • P + b₁ • Q = (ε * lam ^ s) • (a₂ • P + b₂ • Q) := by
    have hRHS : ε • (φ^[s]) (a₂ • P + b₂ • Q) = (ε * lam ^ s) • (a₂ • P + b₂ • Q) := by
      have harg : a₂ • P + b₂ • Q = (a₂ + b₂ * n) • P := by rw [hQ, add_zsmul, mul_zsmul]
      rw [harg, phi_iter_zsmul φ hφ s (a₂ + b₂ * n), smul_smul, smul_smul, mul_assoc]
    rw [hcol, hRHS]
  have h := scaled_collision_degenerate_iff hP hQ hQ_ne (μ := ε * lam ^ s) hcol_scaled
  simpa [Int.cast_mul, Int.cast_pow] using h

/-! ### 4. Exact Combinatorial Count of Degenerate vs Non-Degenerate Collisions -/

/-- For a fixed state (a₂, b₂) ∈ (ZMod r)^2 and secret n ∈ ZMod r, the colliding set
{(a₁, b₁) | a₁ + b₁*n = a₂ + b₂*n} has exact cardinality r, with exactly 1 degenerate
pair (b₁ = b₂) and (r - 1) non-degenerate extractable pairs (b₁ ≠ b₂). -/
theorem card_colliding_and_degenerate {r : ℕ} [Fact (Nat.Prime r)]
    (a₂ b₂ n : ZMod r) :
    (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n)).card = r ∧
    (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 = b₂)).card = 1 ∧
    (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 ≠ b₂)).card = r - 1 := by
  have h1 : (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n)).card = r := by
    have hbij : Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n) =
        Finset.univ.image (fun b₁ : ZMod r => (a₂ + (b₂ - b₁) * n, b₁)) := by
      ext ⟨a₁, b₁⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨b₁, ?_, rfl⟩
        linear_combination -h
      · rintro ⟨b, rfl, rfl⟩
        ring
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), Finset.card_univ, ZMod.card]
  have h2 : (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 = b₂)).card = 1 := by
    have hsing : Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 = b₂) =
        {(a₂, b₂)} := by
      ext ⟨a₁, b₁⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨by linear_combination h, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    rw [hsing, Finset.card_singleton]
  have h3 : (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 ≠ b₂)).card = r - 1 := by
    have hsplit : (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 = b₂)).card +
        (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 ≠ b₂)).card =
        (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n)).card := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 = b₂))
          (Finset.univ.filter (fun p : ZMod r × ZMod r => p.1 + p.2 * n = a₂ + b₂ * n ∧ p.2 ≠ b₂)) := by
        rw [Finset.disjoint_filter]
        intro p _ h1p h2p
        exact h2p.2 h1p.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    omega
  exact ⟨h1, h2, h3⟩

end ECDLP.RhoExtraction
