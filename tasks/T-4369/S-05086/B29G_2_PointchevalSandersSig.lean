import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

namespace B29G_2

open Finset

private lemma sum_zsmul_left {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_zsmul, ih, sum_insert ha]

/-- Pointcheval-Sanders (CT-RSA 2016) Multi-Message Randomizable Bilinear Signatures Theorem
    over ANY bilinear pairing `(G1, G2, M)` and arbitrary attribute `Finset S`. -/
theorem pointcheval_sanders_randomizable_sig {ι G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : G1 → G2 → M)
    (hsmul : ∀ (a b : ℤ) (P : G1) (Q : G2), e (a • P) (b • Q) = (e P Q) ^ (a * b))
    (g1 : G1) (g2 : G2) (S : Finset ι)
    (x h t b y0 : ℤ) (y m : ι → ℤ) :
    let X := x • g2
    let Y := fun i => y i • g2
    let sig1 := h • g1
    let exp := x + ∑ i ∈ S, m i * y i
    let sig2 := exp • sig1
    (e sig1 (X + ∑ i ∈ S, m i • Y i) = e sig2 g2) ∧
    (e (t • sig1) (X + ∑ i ∈ S, m i • Y i) = e (t • sig2) g2) ∧
    ((sig2 + b • (y0 • sig1)) - b • (y0 • sig1) = sig2) := by
  dsimp only
  set exp := x + ∑ i ∈ S, m i * y i
  have hpk : x • g2 + ∑ i ∈ S, m i • (y i • g2) = exp • g2 := by
    have hsum : ∑ i ∈ S, m i • (y i • g2) = (∑ i ∈ S, m i * y i) • g2 := by
      rw [sum_zsmul_left]
      exact sum_congr rfl fun i _ => (mul_zsmul g2 (m i) (y i)).symm
    rw [hsum, ← add_zsmul]
  have h1 : g2 = (1 : ℤ) • g2 := (one_zsmul g2).symm
  refine ⟨?_, ?_, by abel⟩
  · rw [hpk, ← mul_zsmul]
    calc e (h • g1) (exp • g2) = (e g1 g2) ^ (h * exp) := hsmul h exp g1 g2
      _ = (e g1 g2) ^ ((exp * h) * 1) := by congr 1; rw [mul_one, mul_comm]
      _ = e ((exp * h) • g1) ((1 : ℤ) • g2) := (hsmul (exp * h) 1 g1 g2).symm
      _ = e ((exp * h) • g1) g2 := by rw [← h1]
  · rw [hpk, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    calc e ((t * h) • g1) (exp • g2) = (e g1 g2) ^ ((t * h) * exp) := hsmul (t * h) exp g1 g2
      _ = (e g1 g2) ^ ((t * (exp * h)) * 1) := by congr 1; rw [mul_one, mul_assoc, mul_comm h exp]
      _ = e ((t * (exp * h)) • g1) ((1 : ℤ) • g2) := (hsmul (t * (exp * h)) 1 g1 g2).symm
      _ = e ((t * exp * h) • g1) g2 := by rw [← h1, mul_assoc]

end B29G_2
