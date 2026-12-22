import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B32H_1

def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

private lemma round_int (x N : ℤ) (hN : 0 < N) :
    ∃ q : ℤ, -N ≤ 2 * (x - q * N) ∧ 2 * (x - q * N) ≤ N := by
  let q := (2 * x + N) / (2 * N)
  have hdiv : 2 * N * q + (2 * x + N) % (2 * N) = 2 * x + N :=
    Int.mul_ediv_add_emod (2 * x + N) (2 * N)
  have hlt : (2 * x + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos (2 * x + N) (by omega)
  have hge : 0 ≤ (2 * x + N) % (2 * N) := Int.emod_nonneg (2 * x + N) (by omega)
  refine ⟨q, by linarith, by linarith⟩

/-- Eisenstein `ℤ[ω]` Norm-Euclidean Division Contraction Theorem:
    for EVERY `α, β ∈ ℤ[ω]` with `eNorm β > 0`, `∃ q r`, `α = β*q + r`, `4 * eNorm r ≤ 3 * eNorm β`,
    and `0 ≤ eNorm r < eNorm β`! -/
theorem eisenstein_euclidean_domain_contraction (α β : ℤ × ℤ) (hβ : 0 < eNorm β) :
    ∃ q r : ℤ × ℤ,
      α = eAdd (eMul β q) r ∧
      4 * eNorm r ≤ 3 * eNorm β ∧
      0 ≤ eNorm r ∧ eNorm r < eNorm β := by
  set N := eNorm β
  set p := eMul α (eConj β)
  rcases round_int p.1 N hβ with ⟨q1, hq1_lo, hq1_hi⟩
  rcases round_int p.2 N hβ with ⟨q2, hq2_lo, hq2_hi⟩
  let q : ℤ × ℤ := (q1, q2)
  let r : ℤ × ℤ := eSub α (eMul β q)
  have h4le : 4 * eNorm r ≤ 3 * eNorm β := by
    have hnr_eq : eNorm r * N = eNorm (p.1 - q1 * N, p.2 - q2 * N) := by
      have h1 : eMul r (eConj β) = (p.1 - q1 * N, p.2 - q2 * N) := by
        rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
        dsimp only [N, p, q, r, eSub, eMul, eConj, eNorm]
        apply Prod.ext <;> ring
      have hnm : eNorm (eMul r (eConj β)) = eNorm r * eNorm (eConj β) := by
        rcases r with ⟨r1, r2⟩; rcases β with ⟨c, d⟩
        unfold eNorm eMul eConj; dsimp only; ring
      have hnc : eNorm (eConj β) = N := by
        rcases β with ⟨c, d⟩; dsimp only [N]; unfold eNorm eConj; dsimp only; ring
      calc eNorm r * N = eNorm r * eNorm (eConj β) := by rw [hnc]
        _ = eNorm (eMul r (eConj β)) := hnm.symm
        _ = eNorm (p.1 - q1 * N, p.2 - q2 * N) := by rw [h1]
    set u1 := 2 * (p.1 - q1 * N)
    set u2 := 2 * (p.2 - q2 * N)
    have h4n : 4 * eNorm r * N = u1 ^ 2 - u1 * u2 + u2 ^ 2 := by
      calc 4 * eNorm r * N = 4 * (eNorm r * N) := by ring
        _ = 4 * eNorm (p.1 - q1 * N, p.2 - q2 * N) := by rw [hnr_eq]
        _ = u1 ^ 2 - u1 * u2 + u2 ^ 2 := by unfold eNorm; dsimp only [u1, u2]; ring
    have hhex : u1 ^ 2 - u1 * u2 + u2 ^ 2 ≤ 3 * N ^ 2 := by nlinarith
    have hmul : 4 * eNorm r * N ≤ 3 * N * N := by linarith
    nlinarith
  refine ⟨q, r, ?_, h4le, ?_, by omega⟩
  · rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
    dsimp only [q, r, eAdd, eSub, eMul]; apply Prod.ext <;> ring
  · rcases r with ⟨r1, r2⟩
    unfold eNorm; dsimp only
    have h4 : 4 * (r1 ^ 2 - r1 * r2 + r2 ^ 2) = (2 * r1 - r2) ^ 2 + 3 * r2 ^ 2 := by ring
    nlinarith

end B32H_1
