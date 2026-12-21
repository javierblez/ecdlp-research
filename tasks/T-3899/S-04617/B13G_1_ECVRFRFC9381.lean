import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B13G_1

/-- RFC 9381 ECVRF completeness over any `AddCommGroup G`: an honest prover with `Y = x•P`
    and `Gamma = x•H` producing `s = k + c*x` satisfies both verification equations
    `s•P - c•Y = k•P` and `s•H - c•Gamma = k•H`. -/
theorem ecvrf_completeness {G : Type*} [AddCommGroup G]
    (P H Y Gamma : G) (x k c : ℤ)
    (hY : Y = x • P) (hG : Gamma = x • H) :
    (k + c * x) • P - c • Y = k • P ∧ (k + c * x) • H - c • Gamma = k • H := by
  constructor
  · rw [add_zsmul, hY, ← mul_zsmul]; abel
  · rw [add_zsmul, hG, ← mul_zsmul]; abel

/-- RFC 9381 ECVRF output-uniqueness soundness: two accepting transcripts `(c1, s1)` and `(c2, s2)`
    for the same commitments `(U, V)` extract `(s1 - s2)•P = (c1 - c2)•Y` and
    `(s1 - s2)•H = (c1 - c2)•Gamma`, and if `s1 - s2 = (c1 - c2)*x` then `(c1 - c2)•(Gamma - x•H) = 0`. -/
theorem ecvrf_uniqueness_soundness {G : Type*} [AddCommGroup G]
    (P H Y Gamma U V : G) (c1 s1 c2 s2 : ℤ)
    (hP1 : s1 • P - c1 • Y = U) (hH1 : s1 • H - c1 • Gamma = V)
    (hP2 : s2 • P - c2 • Y = U) (hH2 : s2 • H - c2 • Gamma = V) :
    (s1 - s2) • P = (c1 - c2) • Y ∧
    (s1 - s2) • H = (c1 - c2) • Gamma ∧
    ∀ x : ℤ, s1 - s2 = (c1 - c2) * x → (c1 - c2) • (Gamma - x • H) = 0 := by
  have hEP : (s1 - s2) • P = (c1 - c2) • Y := by
    have hdiff : (s1 • P - c1 • Y) - (s2 • P - c2 • Y) = 0 := by rw [hP1, hP2, sub_self]
    have hsub : (s1 - s2) • P - (c1 - c2) • Y = 0 := by
      calc (s1 - s2) • P - (c1 - c2) • Y
          = (s1 • P - s2 • P) - (c1 • Y - c2 • Y) := by rw [sub_zsmul, sub_zsmul]; abel
        _ = (s1 • P - c1 • Y) - (s2 • P - c2 • Y) := by abel
        _ = 0 := hdiff
    exact sub_eq_zero.mp hsub
  have hEH : (s1 - s2) • H = (c1 - c2) • Gamma := by
    have hdiff : (s1 • H - c1 • Gamma) - (s2 • H - c2 • Gamma) = 0 := by rw [hH1, hH2, sub_self]
    have hsub : (s1 - s2) • H - (c1 - c2) • Gamma = 0 := by
      calc (s1 - s2) • H - (c1 - c2) • Gamma
          = (s1 • H - s2 • H) - (c1 • Gamma - c2 • Gamma) := by rw [sub_zsmul, sub_zsmul]; abel
        _ = (s1 • H - c1 • Gamma) - (s2 • H - c2 • Gamma) := by abel
        _ = 0 := hdiff
    exact sub_eq_zero.mp hsub
  refine ⟨hEP, hEH, ?_⟩
  intro x hx
  rw [zsmul_sub, ← hEH, hx, mul_zsmul, sub_self]

end B13G_1
