import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B07A_2

/-- MSB-first signed radix-2 Horner evaluation (covers binary, NAF, wNAF, Booth recodings). -/
def evalSignedAcc (acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | d :: ds => evalSignedAcc (2 * acc + d) ds

def signedLadderAcc {G : Type*} [AddCommGroup G] (P : G) (acc : G) : List ℤ → G
  | [] => acc
  | d :: ds => signedLadderAcc P ((acc + acc) + d • P) ds

/-- Inductive correctness of signed-digit Horner scalar multiplication over any `AddCommGroup G`. -/
theorem signedLadderAcc_correct {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (ds : List ℤ) (k : ℤ), signedLadderAcc P (k • P) ds = evalSignedAcc k ds • P
  | [], k => rfl
  | d :: ds, k => by
    simp only [signedLadderAcc, evalSignedAcc]
    have hstep : k • P + k • P + d • P = (2 * k + d) • P := by
      rw [← add_zsmul, ← add_zsmul]; congr 1; ring
    rw [hstep]
    exact signedLadderAcc_correct P ds (2 * k + d)

/-- Shamir's simultaneous 2-scalar trick accumulator (single doubling per bit for `k1•P + k2•Q`,
    used in ECDSA signature verification and 2D GLV scalar multiplication). -/
def shamirAcc {G : Type*} [AddCommGroup G] (P Q : G) (acc : G) : List (ℤ × ℤ) → G
  | [] => acc
  | (d1, d2) :: ps => shamirAcc P Q ((acc + acc) + d1 • P + d2 • Q) ps

def evalPairAcc (k1 k2 : ℤ) : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (k1, k2)
  | (d1, d2) :: ps => evalPairAcc (2 * k1 + d1) (2 * k2 + d2) ps

/-- Inductive correctness of Shamir's simultaneous 2-scalar multiplication trick. -/
theorem shamirAcc_correct {G : Type*} [AddCommGroup G] (P Q : G) :
    ∀ (ps : List (ℤ × ℤ)) (k1 k2 : ℤ),
      shamirAcc P Q (k1 • P + k2 • Q) ps =
        (evalPairAcc k1 k2 ps).1 • P + (evalPairAcc k1 k2 ps).2 • Q
  | [], k1, k2 => rfl
  | (d1, d2) :: ps, k1, k2 => by
    simp only [shamirAcc, evalPairAcc]
    have hstep : (k1 • P + k2 • Q) + (k1 • P + k2 • Q) + d1 • P + d2 • Q =
        (2 * k1 + d1) • P + (2 * k2 + d2) • Q := by
      have h1 : (2 * k1 + d1) • P = k1 • P + k1 • P + d1 • P := by
        rw [← add_zsmul, ← add_zsmul]; congr 1; ring
      have h2 : (2 * k2 + d2) • Q = k2 • Q + k2 • Q + d2 • Q := by
        rw [← add_zsmul, ← add_zsmul]; congr 1; ring
      rw [h1, h2]
      abel
    rw [hstep]
    exact shamirAcc_correct P Q ps (2 * k1 + d1) (2 * k2 + d2)

end B07A_2
