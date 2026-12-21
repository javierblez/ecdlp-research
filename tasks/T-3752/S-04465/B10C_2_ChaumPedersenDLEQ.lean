import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B10C_2

/-- Chaum-Pedersen (CRYPTO 1992) DLEQ sigma-protocol completeness over any `AddCommGroup G`:
    an honest prover knowing `x` with `Y = x•G` and `Z = x•H` passes both verification equations. -/
theorem chaum_pedersen_completeness {G : Type*} [AddCommGroup G]
    (P H Y Z A B : G) (x k c : ℤ)
    (hY : Y = x • P) (hZ : Z = x • H)
    (hA : A = k • P) (hB : B = k • H) :
    (k + c * x) • P = A + c • Y ∧ (k + c * x) • H = B + c • Z := by
  constructor
  · rw [add_zsmul, mul_zsmul, hA, hY]
  · rw [add_zsmul, mul_zsmul, hB, hZ]

/-- Chaum-Pedersen 2-transcript special soundness: two accepting transcripts `(c1, s1)` and `(c2, s2)`
    for the same first-round commitments `(A, B)` simultaneously extract the shared discrete-log
    quotient `(s1 - s2)•P = (c1 - c2)•Y` and `(s1 - s2)•H = (c1 - c2)•Z`. -/
theorem chaum_pedersen_special_soundness {G : Type*} [AddCommGroup G]
    (P H Y Z A B : G) (c1 s1 c2 s2 : ℤ)
    (hG1 : s1 • P = A + c1 • Y) (hH1 : s1 • H = B + c1 • Z)
    (hG2 : s2 • P = A + c2 • Y) (hH2 : s2 • H = B + c2 • Z) :
    (s1 - s2) • P = (c1 - c2) • Y ∧ (s1 - s2) • H = (c1 - c2) • Z := by
  constructor
  · calc (s1 - s2) • P = s1 • P - s2 • P := by rw [sub_zsmul]; abel
      _ = (A + c1 • Y) - (A + c2 • Y) := by rw [hG1, hG2]
      _ = c1 • Y - c2 • Y := by abel
      _ = (c1 - c2) • Y := by rw [sub_zsmul]; abel
  · calc (s1 - s2) • H = s1 • H - s2 • H := by rw [sub_zsmul]; abel
      _ = (B + c1 • Z) - (B + c2 • Z) := by rw [hH1, hH2]
      _ = c1 • Z - c2 • Z := by abel
      _ = (c1 - c2) • Z := by rw [sub_zsmul]; abel

end B10C_2
