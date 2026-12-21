import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B09F_1

/-- Eisenstein norm `N(a0 + a1*ω) = a0^2 - a0*a1 + a1^2` (where `ω^2 + ω + 1 = 0`). -/
def eNorm (a0 a1 : ℤ) : ℤ := a0 ^ 2 - a0 * a1 + a1 ^ 2

/-- Eisenstein multiplication `(a0 + a1*ω) * (b0 + b1*ω)` for `ω^2 = -1 - ω`. -/
def eMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

/-- Eisenstein conjugate `conj(b0 + b1*ω) = (b0 - b1) - b1*ω` (`conj(ω) = ω^2 = -1 - ω`). -/
def eConj (b : ℤ × ℤ) : ℤ × ℤ := (b.1 - b.2, -b.2)

/-- Exact residual norm factorization: for `e = a * conj(b) - N(b) * q` and `r = a - b * q`,
    `N(e) = N(b) * N(r)` identically over `ℤ`. -/
theorem eisenstein_residual_norm_factor (a b q : ℤ × ℤ) :
    let nb := eNorm b.1 b.2
    let ac := eMul a (eConj b)
    let e0 := ac.1 - nb * q.1
    let e1 := ac.2 - nb * q.2
    let bq := eMul b q
    let r0 := a.1 - bq.1
    let r1 := a.2 - bq.2
    eNorm e0 e1 = nb * eNorm r0 r1 := by
  rcases a with ⟨a0, a1⟩
  rcases b with ⟨b0, b1⟩
  rcases q with ⟨q0, q1⟩
  unfold eNorm eMul eConj
  dsimp only
  ring

/-- Euclidean norm descent in `Z[ω]`: nearest-integer coordinate rounding (`|2*e0| ≤ N(b)`,
    `|2*e1| ≤ N(b)`) guarantees `4 * N(r) ≤ 3 * N(b)` and strict norm drop `N(r) < N(b)`. -/
theorem eisenstein_euclidean_box_descent (a b q : ℤ × ℤ)
    (hb : 0 < eNorm b.1 b.2)
    (h0 : -(eNorm b.1 b.2) ≤ 2 * ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) ∧
          2 * ((eMul a (eConj b)).1 - eNorm b.1 b.2 * q.1) ≤ eNorm b.1 b.2)
    (h1 : -(eNorm b.1 b.2) ≤ 2 * ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) ∧
          2 * ((eMul a (eConj b)).2 - eNorm b.1 b.2 * q.2) ≤ eNorm b.1 b.2) :
    let bq := eMul b q
    let r0 := a.1 - bq.1
    let r1 := a.2 - bq.2
    4 * eNorm r0 r1 ≤ 3 * eNorm b.1 b.2 ∧ eNorm r0 r1 < eNorm b.1 b.2 := by
  dsimp only
  set nb : ℤ := eNorm b.1 b.2
  set e0 : ℤ := (eMul a (eConj b)).1 - nb * q.1
  set e1 : ℤ := (eMul a (eConj b)).2 - nb * q.2
  have hfac : eNorm e0 e1 = nb * eNorm (a.1 - (eMul b q).1) (a.2 - (eMul b q).2) :=
    eisenstein_residual_norm_factor a b q
  have he_bound : 4 * eNorm e0 e1 ≤ 3 * nb ^ 2 := by
    unfold eNorm
    nlinarith [sq_nonneg (2 * e0 - 2 * e1), h0.1, h0.2, h1.1, h1.2]
  have hmul : nb * (4 * eNorm (a.1 - (eMul b q).1) (a.2 - (eMul b q).2)) ≤ nb * (3 * nb) := by
    linarith
  have h43 : 4 * eNorm (a.1 - (eMul b q).1) (a.2 - (eMul b q).2) ≤ 3 * nb := by
    nlinarith
  exact ⟨h43, by linarith⟩

end B09F_1
