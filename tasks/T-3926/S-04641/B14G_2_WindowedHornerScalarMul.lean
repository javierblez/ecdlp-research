import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B14G_2

/-- MSB-first Horner evaluation of an arbitrary signed digit stream `ds : List ℤ` in radix `base`. -/
def hornerVal (base : ℤ) (acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | d :: ds => hornerVal base (base * acc + d) ds

/-- Windowed / signed-digit scalar multiplication loop in radix `base` (e.g. `base = 2^w` for
    `w`-bit fixed windows or signed Booth/wNAF windows): each step performs `base • acc + d • P`. -/
def windowMul {G : Type*} [AddCommGroup G] (base : ℤ) (P : G) (acc : G) : List ℤ → G
  | [] => acc
  | d :: ds => windowMul base P (base • acc + d • P) ds

/-- Generalized loop invariant for arbitrary-radix windowed scalar multiplication over `AddCommGroup G`. -/
theorem windowMul_invariant {G : Type*} [AddCommGroup G] (base : ℤ) (P : G) :
    ∀ (ds : List ℤ) (a : ℤ),
      windowMul base P (a • P) ds = hornerVal base a ds • P
  | [], a => rfl
  | d :: ds, a => by
    simp only [windowMul, hornerVal]
    have hstep : base • (a • P) + d • P = (base * a + d) • P := by
      rw [← mul_zsmul, ← add_zsmul]
    rw [hstep]
    exact windowMul_invariant base P ds (base * a + d)

/-- Top-level correctness of fixed-window / signed-window scalar multiplication starting at `0`. -/
theorem windowMul_correct {G : Type*} [AddCommGroup G] (base : ℤ) (P : G) (ds : List ℤ) :
    windowMul base P 0 ds = hornerVal base 0 ds • P := by
  have h0 : (0 : G) = (0 : ℤ) • P := by simp
  rw [h0]
  exact windowMul_invariant base P ds 0

end B14G_2
