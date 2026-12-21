import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B12E_2

/-- Cramer-Damgård-Schoenmakers (CRYPTO 1994) 1-of-2 Schnorr OR-proof completeness:
    knowing only `x0` for `Y0 = x0•P`, simulating branch 1 as `A1 = s1•P - c1•Y1` and setting
    `c0 = c - c1`, `s0 = k0 + c0*x0` satisfies `c0 + c1 = c` and both verification equations. -/
theorem cds94_or_completeness {G : Type*} [AddCommGroup G]
    (P Y0 Y1 : G) (x0 k0 c c1 s1 : ℤ) (hY0 : Y0 = x0 • P) :
    let A0 := k0 • P
    let A1 := s1 • P - c1 • Y1
    let c0 := c - c1
    let s0 := k0 + c0 * x0
    c0 + c1 = c ∧ s0 • P = A0 + c0 • Y0 ∧ s1 • P = A1 + c1 • Y1 := by
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · rw [add_zsmul, mul_zsmul, hY0]
  · abel

/-- CDS94 2-transcript disjunctive special soundness: any two accepting transcripts with the same
    commitments `(A0, A1)` and distinct total challenges `c ≠ c'` MUST differ on at least one
    branch challenge, extracting an explicit witness relation for either `Y0` or `Y1`. -/
theorem cds94_or_special_soundness {G : Type*} [AddCommGroup G]
    (P Y0 Y1 A0 A1 : G) (c c' c0 c1 c0' c1' s0 s1 s0' s1' : ℤ)
    (hne : c ≠ c')
    (hsum : c0 + c1 = c) (hsum' : c0' + c1' = c')
    (hv0 : s0 • P = A0 + c0 • Y0) (hv1 : s1 • P = A1 + c1 • Y1)
    (hv0' : s0' • P = A0 + c0' • Y0) (hv1' : s1' • P = A1 + c1' • Y1) :
    (c0 ≠ c0' ∧ (s0 - s0') • P = (c0 - c0') • Y0) ∨
    (c1 ≠ c1' ∧ (s1 - s1') • P = (c1 - c1') • Y1) := by
  by_cases h0 : c0 ≠ c0'
  · left
    refine ⟨h0, ?_⟩
    calc (s0 - s0') • P = s0 • P - s0' • P := by rw [sub_zsmul]; abel
      _ = (A0 + c0 • Y0) - (A0 + c0' • Y0) := by rw [hv0, hv0']
      _ = c0 • Y0 - c0' • Y0 := by abel
      _ = (c0 - c0') • Y0 := by rw [sub_zsmul]; abel
  · right
    have h1 : c1 ≠ c1' := by omega
    refine ⟨h1, ?_⟩
    calc (s1 - s1') • P = s1 • P - s1' • P := by rw [sub_zsmul]; abel
      _ = (A1 + c1 • Y1) - (A1 + c1' • Y1) := by rw [hv1, hv1']
      _ = c1 • Y1 - c1' • Y1 := by abel
      _ = (c1 - c1') • Y1 := by rw [sub_zsmul]; abel

end B12E_2
