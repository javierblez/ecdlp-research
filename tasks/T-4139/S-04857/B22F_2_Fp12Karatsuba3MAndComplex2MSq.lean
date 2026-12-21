import Mathlib.Tactic.Ring

namespace B22F_2

/-- `3M_6` Karatsuba dense multiplication in `S[w]/(w^2 - v)` (`F_{p^{12}}` over `F_{p^6}`). -/
def fp12KarMul {S : Type*} [CommRing S] (v : S) (a b : S × S) : S × S :=
  let v0 := a.1 * b.1
  let v1 := a.2 * b.2
  (v0 + v * v1, (a.1 + a.2) * (b.1 + b.2) - v0 - v1)

/-- `2M_6` Complex Squaring in `S[w]/(w^2 - v)` (2 multiplications in `F_{p^6}` instead of 3!). -/
def fp12ComplexSq {S : Type*} [CommRing S] (v : S) (a : S × S) : S × S :=
  let ab := a.1 * a.2
  let s := (a.1 + a.2) * (a.1 + v * a.2)
  (s - ab - v * ab, 2 * ab)

/-- Quadratic norm `N_{12/6}(a0 + a1*w) = a0^2 - v*a1^2`. -/
def fp12Norm {S : Type*} [CommRing S] (v : S) (a : S × S) : S :=
  a.1 ^ 2 - v * a.2 ^ 2

/-- `F_{p^{12}}/F_{p^6}` `3M_6` Karatsuba Multiplication, `2M_6` Complex Squaring, and Norm
    Multiplicativity Theorem over ANY `CommRing S`. -/
theorem fp12_3m_karatsuba_and_2m_complex_sq {S : Type*} [CommRing S] (v : S) (a b c : S × S) :
    (fp12KarMul v a b = (a.1 * b.1 + v * a.2 * b.2, a.1 * b.2 + a.2 * b.1)) ∧
    (fp12KarMul v a b = fp12KarMul v b a) ∧
    (fp12KarMul v (fp12KarMul v a b) c = fp12KarMul v a (fp12KarMul v b c)) ∧
    (fp12ComplexSq v a = fp12KarMul v a a) ∧
    (fp12Norm v (fp12KarMul v a b) = fp12Norm v a * fp12Norm v b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fp12KarMul; apply Prod.ext <;> ring
  · unfold fp12KarMul; apply Prod.ext <;> ring
  · unfold fp12KarMul; apply Prod.ext <;> ring
  · unfold fp12ComplexSq fp12KarMul; apply Prod.ext <;> ring
  · unfold fp12Norm fp12KarMul; dsimp only; ring

end B22F_2
