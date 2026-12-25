import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# T-9066 (`ECDLP.R959.H2`): soundness of G_6-folded class-collision DLP extraction

Standalone Lean 4 + Mathlib formalization over `ZMod r` for prime `r`.
Scalars represent points `X = [a]P + [b]Q = [a + n b]P` with hidden
discrete logarithm `n = log_P Q`.  For a class collision
`a_j + n b_j = u (a_i + n b_i)` folded by an automorphism scalar `u`,
we prove:
1. extraction `n = (a_j - u a_i) * (u b_i - b_j)^{-1}` when
   `u b_i - b_j` is invertible;
2. degenerate case `u b_i = b_j` forces `a_j = u a_i`, giving the
   trivial self-collision `(a_j,b_j) = (u a_i, u b_i)` which holds for
   every `n` and carries no discrete-log information;
3. combined soundness: every collision either yields exact `n` or is
   such a trivial self-collision.
-/

namespace ECDLP.R959

section GLVCollisionSoundness

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Extraction theorem for a folded class collision with invertible
denominator `u * b_i - b_j`. -/
theorem extraction (u n ai bi aj bj : ZMod r)
    (hcoll : aj + n * bj = u * (ai + n * bi))
    (hunit : IsUnit (u * bi - bj)) :
    n = (aj - u * ai) * (u * bi - bj)⁻¹ := by
  have hne : u * bi - bj ≠ 0 := isUnit_iff_ne_zero.mp hunit
  have hrel : (u * bi - bj) * n = aj - u * ai := by
    linear_combination -hcoll
  calc
    n = n * (u * bi - bj) * (u * bi - bj)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = (aj - u * ai) * (u * bi - bj)⁻¹ := by
      rw [mul_comm n (u * bi - bj)]
      rw [hrel]

/-- Degenerate case: if `u * b_i = b_j`, a genuine collision forces
`a_j = u * a_i`, so the pair is `(a_j, b_j) = (u a_i, u b_i)`. -/
theorem degenerate_case (u n ai bi aj bj : ZMod r)
    (hcoll : aj + n * bj = u * (ai + n * bi))
    (hdeg : u * bi = bj) :
    aj = u * ai ∧ bj = u * bi := by
  have hrel : (u * bi - bj) * n = aj - u * ai := by
    linear_combination -hcoll
  rw [hdeg, sub_self, zero_mul] at hrel
  exact ⟨(sub_eq_zero.mp hrel.symm), hdeg.symm⟩

/-- A trivial self-collision `(a_j,b_j) = (u a_i, u b_i)` satisfies the
collision equation identically for every hidden `n`, hence carries no
information about `n`. -/
theorem degenerate_no_info (u ai bi aj bj : ZMod r)
    (hdeg : u * bi = bj) (haj : aj = u * ai) :
    ∀ n : ZMod r, aj + n * bj = u * (ai + n * bi) := by
  intro n
  rw [haj, ← hdeg]
  ring

/-- **`ECDLP.R959.H2`**: combined soundness of G_6-folded class-collision
discrete-log extraction, including the degenerate self-collision branch. -/
theorem H2 :
    (∀ u n ai bi aj bj : ZMod r,
      aj + n * bj = u * (ai + n * bi) →
      IsUnit (u * bi - bj) →
      n = (aj - u * ai) * (u * bi - bj)⁻¹) ∧
    (∀ u n ai bi aj bj : ZMod r,
      aj + n * bj = u * (ai + n * bi) →
      u * bi = bj →
      aj = u * ai ∧ bj = u * bi) ∧
    (∀ u ai bi aj bj : ZMod r,
      u * bi = bj → aj = u * ai →
      ∀ n : ZMod r, aj + n * bj = u * (ai + n * bi)) ∧
    (∀ u n ai bi aj bj : ZMod r,
      aj + n * bj = u * (ai + n * bi) →
      (IsUnit (u * bi - bj) ∧
        n = (aj - u * ai) * (u * bi - bj)⁻¹) ∨
      (aj = u * ai ∧ bj = u * bi)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u n ai bi aj bj hcoll hunit
    exact extraction u n ai bi aj bj hcoll hunit
  · intro u n ai bi aj bj hcoll hdeg
    exact degenerate_case u n ai bi aj bj hcoll hdeg
  · intro u ai bi aj bj hdeg haj n
    exact degenerate_no_info u ai bi aj bj hdeg haj n
  · intro u n ai bi aj bj hcoll
    by_cases hzero : u * bi - bj = 0
    · right
      have hdeg : u * bi = bj := sub_eq_zero.mp hzero
      exact degenerate_case u n ai bi aj bj hcoll hdeg
    · left
      have hunit : IsUnit (u * bi - bj) := isUnit_iff_ne_zero.mpr hzero
      exact ⟨hunit, extraction u n ai bi aj bj hcoll hunit⟩

end GLVCollisionSoundness

end ECDLP.R959
