import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B06C_2

/-- Bulletproofs Inner Product Argument (IPA) 2-to-1 folding completeness over any `AddCommGroup G`:
    for commitment `P = a1•G1 + a2•G2`, cross-terms `L = a1•G2`, `R = a2•G1`, and challenge `u`,
    the folded witness `a' = u*a1 + a2` against `G' = G1 + u•G2` satisfies
    `a' • G' = u^2 • L + u • P + R`. -/
theorem ipa_folding_complete {G : Type*} [AddCommGroup G]
    (G1 G2 P L R : G) (a1 a2 u : ℤ)
    (hP : P = a1 • G1 + a2 • G2)
    (hL : L = a1 • G2)
    (hR : R = a2 • G1) :
    (u * a1 + a2) • (G1 + u • G2) = u ^ 2 • L + u • P + R := by
  rw [hP, hL, hR, zsmul_add, add_zsmul, add_zsmul, zsmul_add,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  have h1 : u * a1 * u = u ^ 2 * a1 := by ring
  have h2 : a2 * u = u * a2 := by ring
  rw [h1, h2]
  abel

/-- 3-transcript IPA Vandermonde special-soundness elimination: given 3 challenges `u1, u2, u3`
    with folded commitments `Q_i = u_i^2 • L + u_i • P + R`, the exact Lagrange combination
    eliminates `L` and `R` simultaneously to isolate `((u2 - u1)*(u3 - u1)*(u3 - u2)) • P`. -/
theorem ipa_three_transcript_vandermonde {G : Type*} [AddCommGroup G]
    (P L R Q1 Q2 Q3 : G) (u1 u2 u3 : ℤ)
    (h1 : Q1 = u1 ^ 2 • L + u1 • P + R)
    (h2 : Q2 = u2 ^ 2 • L + u2 • P + R)
    (h3 : Q3 = u3 ^ 2 • L + u3 • P + R) :
    ((u2 ^ 2 - u3 ^ 2)) • Q1 + ((u3 ^ 2 - u1 ^ 2)) • Q2 + ((u1 ^ 2 - u2 ^ 2)) • Q3 =
      ((u2 - u1) * (u3 - u1) * (u3 - u2)) • P := by
  rw [h1, h2, h3]
  simp only [zsmul_add, ← mul_zsmul]
  have hL :
      ((u2 ^ 2 - u3 ^ 2) * u1 ^ 2) • L + ((u3 ^ 2 - u1 ^ 2) * u2 ^ 2) • L +
        ((u1 ^ 2 - u2 ^ 2) * u3 ^ 2) • L = 0 := by
    rw [← add_zsmul, ← add_zsmul]
    have : (u2 ^ 2 - u3 ^ 2) * u1 ^ 2 + (u3 ^ 2 - u1 ^ 2) * u2 ^ 2 + (u1 ^ 2 - u2 ^ 2) * u3 ^ 2 = 0 := by ring
    rw [this, zero_zsmul]
  have hR :
      (u2 ^ 2 - u3 ^ 2) • R + (u3 ^ 2 - u1 ^ 2) • R + (u1 ^ 2 - u2 ^ 2) • R = 0 := by
    rw [← add_zsmul, ← add_zsmul]
    have : (u2 ^ 2 - u3 ^ 2) + (u3 ^ 2 - u1 ^ 2) + (u1 ^ 2 - u2 ^ 2) = 0 := by ring
    rw [this, zero_zsmul]
  have hP :
      ((u2 ^ 2 - u3 ^ 2) * u1) • P + ((u3 ^ 2 - u1 ^ 2) * u2) • P + ((u1 ^ 2 - u2 ^ 2) * u3) • P =
      ((u2 - u1) * (u3 - u1) * (u3 - u2)) • P := by
    rw [← add_zsmul, ← add_zsmul]
    congr 1
    ring
  calc
    ((u2 ^ 2 - u3 ^ 2) * u1 ^ 2) • L + ((u2 ^ 2 - u3 ^ 2) * u1) • P + (u2 ^ 2 - u3 ^ 2) • R +
      (((u3 ^ 2 - u1 ^ 2) * u2 ^ 2) • L + ((u3 ^ 2 - u1 ^ 2) * u2) • P + (u3 ^ 2 - u1 ^ 2) • R) +
      (((u1 ^ 2 - u2 ^ 2) * u3 ^ 2) • L + ((u1 ^ 2 - u2 ^ 2) * u3) • P + (u1 ^ 2 - u2 ^ 2) • R)
        = (((u2 ^ 2 - u3 ^ 2) * u1 ^ 2) • L + ((u3 ^ 2 - u1 ^ 2) * u2 ^ 2) • L + ((u1 ^ 2 - u2 ^ 2) * u3 ^ 2) • L) +
          (((u2 ^ 2 - u3 ^ 2) * u1) • P + ((u3 ^ 2 - u1 ^ 2) * u2) • P + ((u1 ^ 2 - u2 ^ 2) * u3) • P) +
          ((u2 ^ 2 - u3 ^ 2) • R + (u3 ^ 2 - u1 ^ 2) • R + (u1 ^ 2 - u2 ^ 2) • R) := by abel
    _ = 0 + ((u2 - u1) * (u3 - u1) * (u3 - u2)) • P + 0 := by rw [hL, hP, hR]
    _ = ((u2 - u1) * (u3 - u1) * (u3 - u2)) • P := by abel

end B06C_2
