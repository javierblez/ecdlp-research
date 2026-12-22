import Mathlib.Tactic

namespace ECDLP.R307

/-- 2-member Abe-Okubo-Suzuki (AOS) ring signature closure completeness. -/
theorem aos_ring_closure {G : Type*} [AddCommGroup G]
    (G0 P0 P1 R0 R1 : G) (x0 k e0 e1 s0 s1 : ℤ)
    (hP0 : P0 = x0 • G0) (hR0 : R0 = k • G0)
    (hR1 : R1 = s1 • G0 + e1 • P1) (hs0 : s0 = k - e0 * x0) :
    (s0 • G0 + e0 • P0 = R0) ∧ ((s0 • G0 + e0 • P0) + (s1 • G0 + e1 • P1) = R0 + R1) := by
  have h0 : s0 • G0 + e0 • P0 = R0 := by
    subst hP0 hR0 hs0
    rw [← mul_zsmul, ← add_zsmul]
    congr 1; ring
  exact ⟨h0, by rw [h0, hR1]⟩

end ECDLP.R307
