import Mathlib.Tactic

namespace ECDLP.R301

/-- Cross-chain atomic-swap secret linkage: equal extracted offsets `s1 - s1' = t = s2 - s2'` lock both `T1, T2`. -/
theorem adaptor_cross_chain_link {G : Type*} [AddCommGroup G]
    (G1 G2 T1 T2 : G) (s1 sp1 s2 sp2 t : ℤ)
    (h1 : (s1 - sp1) • G1 = T1) (h2 : (s2 - sp2) • G2 = T2)
    (ht1 : s1 - sp1 = t) (ht2 : s2 - sp2 = t) :
    T1 = t • G1 ∧ T2 = t • G2 := by
  rw [ht1] at h1; rw [ht2] at h2
  exact ⟨h1.symm, h2.symm⟩

end ECDLP.R301
