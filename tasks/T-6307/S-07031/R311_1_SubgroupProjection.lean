import Mathlib.Tactic

namespace ECDLP.R311

/-- Pohlig-Hellman subgroup projection: multiplying by cofactor `n2` isolates `d mod n1`. -/
theorem pohlig_subgroup_proj {G : Type*} [AddCommGroup G]
    (G0 Q : G) (d d1 q n1 n2 : ℤ)
    (hQ : Q = d • G0) (hn : (n1 * n2) • G0 = 0) (hd : d = d1 + q * n1) :
    n2 • Q = d1 • (n2 • G0) := by
  calc n2 • Q = (n2 * (d1 + q * n1)) • G0 := by rw [hQ, hd, ← mul_zsmul]
    _ = (d1 * n2 + q * (n1 * n2)) • G0 := by congr 1; ring
    _ = d1 • (n2 • G0) + q • ((n1 * n2) • G0) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = d1 • (n2 • G0) := by rw [hn, smul_zero, add_zero]

end ECDLP.R311
