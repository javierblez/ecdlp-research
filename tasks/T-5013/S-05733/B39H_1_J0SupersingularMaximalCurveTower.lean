import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B39H_1

def trSeq {R : Type*} [CommRing R] (t p : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | n + 2 => t * trSeq t p (n + 1) - p * trSeq t p n

/-- Universal `j = 0` Supersingular (`t = 0`, `p ≡ 2 mod 3`) Frobenius Trace Tower, Hasse-Weil
    Maximal/Minimal Extension Group Orders `(p^k - (-1)^k)^2` & Full `(p + 1)`-Torsion Theorem. -/
theorem j0_supersingular_trace_tower_and_maximal_curve {R : Type*} [CommRing R] (p : R) :
    (∀ k : ℕ, trSeq 0 p (2 * k) = 2 * (-p) ^ k ∧ trSeq 0 p (2 * k + 1) = 0) ∧
    (∀ k : ℕ, p ^ (2 * k) + 1 - trSeq 0 p (2 * k) = (p ^ k - (-1 : R) ^ k) ^ 2 ∧
      p ^ (2 * k + 1) + 1 - trSeq 0 p (2 * k + 1) = p ^ (2 * k + 1) + 1) ∧
    (p ^ 2 + 1 - trSeq 0 p 2 = (p + 1) ^ 2) := by
  have htr : ∀ k : ℕ, trSeq 0 p (2 * k) = 2 * (-p) ^ k ∧ trSeq 0 p (2 * k + 1) = 0 := by
    intro k
    induction k with
    | zero => simp [trSeq]
    | succ m ih =>
      rcases ih with ⟨he, ho⟩
      constructor
      · have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2]; unfold trSeq; rw [he]; ring
      · have h3 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        rw [h3]; unfold trSeq; rw [ho]; ring
  refine ⟨htr, ?_, ?_⟩
  · intro k
    rcases htr k with ⟨he, ho⟩
    rw [he, ho]
    constructor
    · have hp2 : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      have hnp : (-p) ^ k = (-1 : R) ^ k * p ^ k := by rw [← mul_pow]; congr 1; ring
      have h1sq : ((-1 : R) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hp2, hnp]
      calc (p ^ k) ^ 2 + 1 - 2 * ((-1 : R) ^ k * p ^ k)
          = (p ^ k) ^ 2 + ((-1 : R) ^ k) ^ 2 - 2 * ((-1 : R) ^ k * p ^ k) := by rw [h1sq]
        _ = (p ^ k - (-1 : R) ^ k) ^ 2 := by ring
    · ring
  · have h2 := (htr 1).1
    simp only [mul_one, pow_one] at h2
    rw [h2]; ring

theorem j0_supersingular_fp2_full_p_plus_1_torsion {G : Type*} [AddCommGroup G]
    (π : G →+ G) (p : ℤ) (hss : ∀ Q : G, π (π Q) + p • Q = 0) :
    ∀ Q : G, π (π Q) = Q → (p + 1) • Q = 0 := by
  intro Q hfp2
  have h := hss Q
  rw [hfp2] at h
  rw [add_zsmul, one_zsmul, add_comm]
  exact h

end B39H_1
