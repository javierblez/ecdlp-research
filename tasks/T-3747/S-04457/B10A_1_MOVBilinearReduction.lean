import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B10A_1

/-- Abstract bilinear pairing `e : G1 → G2 → M` (such as Weil or Tate pairing) transferring
    additive scalar multiplication in `G1` to multiplicative exponentiation in `M`. -/
structure BilinearPairing (G1 G2 M : Type*) [AddCommGroup G1] [AddCommGroup G2] [CommGroup M] where
  pair : G1 → G2 → M
  add_left : ∀ (P1 P2 : G1) (Q : G2), pair (P1 + P2) Q = pair P1 Q * pair P2 Q
  zsmul_left : ∀ (a : ℤ) (P : G1) (Q : G2), pair (a • P) Q = pair P Q ^ a
  zsmul_right : ∀ (b : ℤ) (P : G1) (Q : G2), pair P (b • Q) = pair P Q ^ b

/-- Forward MOV / Frey-Rück reduction: any ECDLP instance `Q = x • P` maps to an exact
    multiplicative DLP instance `e(Q, R) = e(P, R)^x` in the target group `M`. -/
theorem mov_forward_transfer {G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : BilinearPairing G1 G2 M) (P Q : G1) (R : G2) (x : ℤ)
    (hQ : Q = x • P) :
    e.pair Q R = e.pair P R ^ x := by
  rw [hQ, e.zsmul_left]

/-- Non-degenerate MOV extraction: if `g = e(P, R)` has exact order `r` (`g^d = 1 ↔ r ∣ d`),
    then solving the target-group DLP `e(P, R)^x' = e(Q, R)` recovers `x mod r` iff `r ∣ (x' - x)`. -/
theorem mov_exact_dlog_extraction {G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : BilinearPairing G1 G2 M) (P Q : G1) (R : G2) (r x x' : ℤ)
    (hQ : Q = x • P)
    (hord : ∀ d : ℤ, e.pair P R ^ d = 1 ↔ r ∣ d) :
    e.pair P R ^ x' = e.pair Q R ↔ r ∣ (x' - x) := by
  rw [mov_forward_transfer e P Q R x hQ, ← hord (x' - x)]
  have hsub : e.pair P R ^ (x' - x) * e.pair P R ^ x = e.pair P R ^ x' := by
    rw [← e.zsmul_left, ← e.zsmul_left, ← e.zsmul_left, ← e.add_left, ← add_zsmul, sub_add_cancel]
  constructor
  · intro h
    apply mul_right_cancel (b := e.pair P R ^ x)
    rw [hsub, h, one_mul]
  · intro h
    rw [← hsub, h, one_mul]

end B10A_1
