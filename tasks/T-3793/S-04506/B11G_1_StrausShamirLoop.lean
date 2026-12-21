import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B11G_1

/-- MSB-first integer value of a bit list `bits : List Bool` with accumulator `acc`. -/
def bitsAux (acc : ℤ) : List Bool → ℤ
  | [] => acc
  | b :: bs => bitsAux (2 * acc + if b then 1 else 0) bs

/-- Straus / Shamir simultaneous 2-scalar multiplication loop using a single doubling per bit
    pair and a 4-entry table `{0, P, Q, P + Q}` (used in ECDSA verification and GLV). -/
def shamirAux {G : Type*} [AddCommGroup G] (P Q : G) (acc : G) : List (Bool × Bool) → G
  | [] => acc
  | (b1, b2) :: bs =>
    let step := (acc + acc) + (if b1 then P else 0) + (if b2 then Q else 0)
    shamirAux P Q step bs

/-- Generalized accumulator invariant for Straus/Shamir simultaneous 2-scalar multiplication. -/
theorem shamirAux_correct {G : Type*} [AddCommGroup G] (P Q : G) :
    ∀ (bs : List (Bool × Bool)) (a1 a2 : ℤ),
      shamirAux P Q (a1 • P + a2 • Q) bs =
        bitsAux a1 (bs.map Prod.fst) • P + bitsAux a2 (bs.map Prod.snd) • Q
  | [], a1, a2 => rfl
  | (b1, b2) :: bs, a1, a2 => by
    simp only [shamirAux, List.map_cons, bitsAux]
    have hstep :
        ((a1 • P + a2 • Q) + (a1 • P + a2 • Q)) +
          (if b1 then P else 0) + (if b2 then Q else 0) =
        (2 * a1 + if b1 then 1 else 0) • P + (2 * a2 + if b2 then 1 else 0) • Q := by
      cases b1 <;> cases b2 <;> simp [add_zsmul, mul_zsmul, two_zsmul] <;> abel
    rw [hstep]
    exact shamirAux_correct P Q bs _ _

/-- Exact top-level correctness of Straus/Shamir simultaneous 2-scalar multiplication starting at `0`. -/
theorem shamirMul_correct {G : Type*} [AddCommGroup G] (P Q : G) (bs : List (Bool × Bool)) :
    shamirAux P Q 0 bs =
      bitsAux 0 (bs.map Prod.fst) • P + bitsAux 0 (bs.map Prod.snd) • Q := by
  have h0 : (0 : G) = (0 : ℤ) • P + (0 : ℤ) • Q := by simp
  rw [h0]
  exact shamirAux_correct P Q bs 0 0

end B11G_1
