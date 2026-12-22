import Mathlib.Tactic

namespace ECDLP.R314

/-- Exact Pollard's Rho collision discrete-log extraction `(binv * (a1 - a2)) • G0 = Q` modulo group order `n`. -/
theorem rho_linear_collision {G : Type*} [AddCommGroup G]
    (G0 Q : G) (a1 b1 a2 b2 binv k m n : ℤ)
    (hQ : Q = k • G0) (hn : n • G0 = 0)
    (hcol : a1 • G0 + b1 • Q = a2 • G0 + b2 • Q)
    (hinv : (b2 - b1) * binv = 1 + m * n) :
    (binv * (a1 - a2)) • G0 = Q := by
  have h1 : (a1 - a2) • G0 = (b2 - b1) • Q := by
    have hsub : (a1 • G0 + b1 • Q) - (a2 • G0 + b1 • Q) = (a2 • G0 + b2 • Q) - (a2 • G0 + b1 • Q) := by
      rw [hcol]
    calc (a1 - a2) • G0 = (a1 • G0 + b1 • Q) - (a2 • G0 + b1 • Q) := by rw [sub_zsmul]; abel
      _ = (a2 • G0 + b2 • Q) - (a2 • G0 + b1 • Q) := hsub
      _ = (b2 - b1) • Q := by rw [sub_zsmul]; abel
  calc (binv * (a1 - a2)) • G0 = binv • ((a1 - a2) • G0) := by rw [mul_zsmul]
    _ = binv • ((b2 - b1) • Q) := by rw [h1]
    _ = ((b2 - b1) * binv) • Q := by rw [← mul_zsmul]; congr 1; ring
    _ = (1 + m * n) • (k • G0) := by rw [hinv, hQ]
    _ = k • G0 + (m * k) • (n • G0) := by
          rw [← mul_zsmul]
          have h2 : (1 + m * n) * k = k + (m * k) * n := by ring
          rw [h2, add_zsmul, mul_zsmul]
    _ = Q := by rw [hn, smul_zero, add_zero, hQ]

end ECDLP.R314
