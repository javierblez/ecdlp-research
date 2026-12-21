import Mathlib.Tactic.Ring

namespace B10B_1

/-- Top quadratic extension `R[w] / (w^2 - v)` (modeling `F_{p^12} / F_{p^6}` on BN and BLS12). -/
def qMul {R : Type*} [CommRing R] (v : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + v * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Frobenius conjugation `w ↦ -w` (`p^6`-power Frobenius in `F_{p^12} / F_{p^6}`). -/
def qConj {R : Type*} [CommRing R] (a : R × R) : R × R := (a.1, -a.2)

/-- Relative norm `N_{12/6}(a0 + a1*w) = a0^2 - v * a1^2`. -/
def qNorm {R : Type*} [CommRing R] (v : R) (a : R × R) : R := a.1 ^ 2 - v * a.2 ^ 2

/-- Commutativity and associativity of `qMul v` over any `CommRing R`. -/
theorem qMul_comm_assoc {R : Type*} [CommRing R] (v : R) (a b c : R × R) :
    qMul v a b = qMul v b a ∧ qMul v (qMul v a b) c = qMul v a (qMul v b c) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
  unfold qMul
  exact ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩

/-- Conjugation `qConj` is an involutive multiplicative homomorphism and `qNorm v` is multiplicative. -/
theorem qConj_aut_and_qNorm_mul {R : Type*} [CommRing R] (v : R) (a b : R × R) :
    qConj (qConj a) = a ∧
    qConj (qMul v a b) = qMul v (qConj a) (qConj b) ∧
    qNorm v (qMul v a b) = qNorm v a * qNorm v b := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  unfold qConj qMul qNorm
  refine ⟨Prod.ext rfl (by ring), Prod.ext (by ring) (by ring), by ring⟩

end B10B_1
