import Mathlib.Tactic

namespace ECDLP.R327

/-- Schnorr special-soundness forking extraction. -/
theorem H1 (r : ℕ) [Fact (Nat.Prime r)]
    (d k e1 e2 s1 s2 : ZMod r)
    (hs1 : s1 = k + e1 * d) (hs2 : s2 = k + e2 * d)
    (hden : e1 - e2 ≠ 0) :
    d = (s1 - s2) / (e1 - e2) := by
  have hmul : (e1 - e2) * d = s1 - s2 := by
    linear_combination hs2 - hs1
  rw [eq_div_iff hden]
  rw [mul_comm]
  exact hmul

/-- ECDSA nonce-reuse elimination of both nonce and private key. -/
theorem H2 (r : ℕ) [Fact (Nat.Prime r)]
    (k d x z1 z2 s1 s2 : ZMod r)
    (hs1 : s1 * k = z1 + x * d) (hs2 : s2 * k = z2 + x * d)
    (hden : s1 - s2 ≠ 0) (hx : x ≠ 0) :
    (s1 - s2) * k = z1 - z2 ∧
    (s1 * z2 - s2 * z1) + (s1 - s2) * x * d = 0 ∧
    k = (z1 - z2) / (s1 - s2) ∧
    d = -(s1 * z2 - s2 * z1) / ((s1 - s2) * x) := by
  have hk : (s1 - s2) * k = z1 - z2 := by
    linear_combination hs1 - hs2
  have hd : (s1 * z2 - s2 * z1) + (s1 - s2) * x * d = 0 := by
    linear_combination s2 * hs1 - s1 * hs2
  have hkdiv : k = (z1 - z2) / (s1 - s2) := by
    rw [eq_div_iff hden]
    rw [mul_comm]
    exact hk
  have hxden : (s1 - s2) * x ≠ 0 := mul_ne_zero hden hx
  have hddiv : d = -(s1 * z2 - s2 * z1) / ((s1 - s2) * x) := by
    rw [eq_div_iff hxden]
    linear_combination hd
  exact ⟨hk, hd, hkdiv, hddiv⟩

/-- `ECDLP.R327.H3`: Schnorr completeness `sP = R + eQ` when
`Q = dP`, `R = kP`, and `s = k + e d`. -/
theorem H3 {G : Type*} [AddCommGroup G] (P Q R : G) (d k e s : ℕ)
    (hQ : Q = d • P) (hR : R = k • P) (hs : s = k + e * d) :
    s • P = R + e • Q := by
  rw [hQ, hR, hs]
  rw [add_smul, mul_smul]

/-- `ECDLP.R327.main`: packaged synthesis of Schnorr forking extraction,
ECDSA nonce-reuse elimination, and Schnorr verification completeness. -/
theorem main (r : ℕ) [Fact (Nat.Prime r)]
    (d k e1 e2 s1 s2 : ZMod r)
    (hs1 : s1 = k + e1 * d) (hs2 : s2 = k + e2 * d)
    (hden : e1 - e2 ≠ 0)
    (kE dE xE z1 z2 s1E s2E : ZMod r)
    (hEs1 : s1E * kE = z1 + xE * dE)
    (hEs2 : s2E * kE = z2 + xE * dE)
    (hEden : s1E - s2E ≠ 0) (hxE : xE ≠ 0)
    {G : Type*} [AddCommGroup G] (P Q R : G) (dG kG eG sG : ℕ)
    (hQ : Q = dG • P) (hR : R = kG • P) (hS : sG = kG + eG * dG) :
    (d = (s1 - s2) / (e1 - e2)) ∧
    ((s1E - s2E) * kE = z1 - z2 ∧
      (s1E * z2 - s2E * z1) + (s1E - s2E) * xE * dE = 0 ∧
      kE = (z1 - z2) / (s1E - s2E) ∧
      dE = -(s1E * z2 - s2E * z1) / ((s1E - s2E) * xE)) ∧
    (sG • P = R + eG • Q) := by
  exact ⟨H1 r d k e1 e2 s1 s2 hs1 hs2 hden,
    H2 r kE dE xE z1 z2 s1E s2E hEs1 hEs2 hEden hxE,
    H3 P Q R dG kG eG sG hQ hR hS⟩

end ECDLP.R327
