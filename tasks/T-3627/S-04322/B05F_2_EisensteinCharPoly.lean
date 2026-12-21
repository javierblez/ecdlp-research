import Mathlib.Tactic.Ring

namespace B05F_2

/-- Multiplication in `ℤ[ω]` (`ω^2 + ω + 1 = 0`) represented as pairs `(a, b) ↦ a + b*ω`. -/
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
def eScale (k : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (k * x.1, k * x.2)
def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
def eTrace (x : ℤ × ℤ) : ℤ := 2 * x.1 - x.2
def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Conjugate sum equals rational trace and conjugate product equals rational norm in `ℤ[ω]`. -/
theorem eisenstein_conj_trace_norm (x : ℤ × ℤ) :
    eAdd x (eConj x) = (eTrace x, 0) ∧
    eMul x (eConj x) = (eNorm x, 0) := by
  unfold eAdd eMul eConj eTrace eNorm
  constructor <;> (ext <;> dsimp only <;> ring)

/-- Every Frobenius endomorphism `π = c + d*ω ∈ ℤ[ω]` satisfies its exact characteristic equation
    `π^2 - t*π + p = 0` in `ℤ[ω]`, where `t = 2c - d` and `p = N(π) = c^2 - c*d + d^2`. -/
theorem frobenius_char_poly_in_eisenstein (pi : ℤ × ℤ) :
    eAdd (eSub (eMul pi pi) (eScale (eTrace pi) pi)) (eNorm pi, 0) = (0, 0) := by
  unfold eAdd eSub eMul eScale eTrace eNorm
  ext <;> dsimp only <;> ring

/-- Exact ring associativity and commutativity of Eisenstein multiplication `eMul`. -/
theorem eisenstein_mul_comm_assoc (x y z : ℤ × ℤ) :
    eMul x y = eMul y x ∧ eMul (eMul x y) z = eMul x (eMul y z) := by
  unfold eMul
  constructor <;> (ext <;> dsimp only <;> ring)

end B05F_2
