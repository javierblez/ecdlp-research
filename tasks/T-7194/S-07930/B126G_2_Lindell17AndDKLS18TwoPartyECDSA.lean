import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B126G_2

/-- `Lindell17` (CRYPTO 2017) & `DKLS18`/`DKLS23` (IEEE S&P 2018) Two-Party Threshold `ECDSA`:
    Multiplicative-Share Signing, `OLE`-Based Additive Signing, `BIP-62` Low-`S` Mirror & Cheat Residual Theorem. -/
theorem lindell17_and_dkls18_two_party_ecdsa
    {F G : Type*} [CommRing F] [AddCommGroup G]
    (smul : F → G → G)
    (h_addL : ∀ (a b : F) (P : G), smul (a + b) P = smul a P + smul b P)
    (h_mul : ∀ (a b : F) (P : G), smul (a * b) P = smul a (smul b P))
    (h_negR : ∀ (a : F) (P : G), smul a (-P) = -smul a P) :
    (∀ (x1 x2 k1 k1_inv k2 k2_inv m r : F) (G_g : G),
      k1 * k1_inv = 1 → k2 * k2_inv = 1 →
      let Q := smul (x1 * x2) G_g
      let R := smul (k1 * k2) G_g
      let s2 := k2_inv * (m + r * (x1 * x2))
      let s := k1_inv * s2
      smul s R = smul m G_g + smul r Q ∧
      smul (-s) (-R) = smul m G_g + smul r Q) ∧
    (∀ (x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r : F) (G_g : G),
      k1 * k1_inv = 1 → k2 * k2_inv = 1 →
      u1 + u2 = k1 * k2 →
      t1 + t2 = k1 * k2 * (x1 + x2) →
      let Q := smul (x1 + x2) G_g
      let R := smul (k1_inv * k2_inv) G_g
      let s1 := m * u1 + r * t1
      let s2 := m * u2 + r * t2
      smul (s1 + s2) R = smul m G_g + smul r Q) ∧
    (∀ (x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r δ : F) (G_g : G),
      k1 * k1_inv = 1 → k2 * k2_inv = 1 →
      u1 + u2 = k1 * k2 →
      t1 + t2 = k1 * k2 * (x1 + x2) →
      let Q := smul (x1 + x2) G_g
      let R := smul (k1_inv * k2_inv) G_g
      let s1 := m * u1 + r * t1
      let s2 := m * u2 + r * t2
      smul (s1 + (s2 + δ)) R - (smul m G_g + smul r Q) = smul δ R) := by
  have h_zeroL : ∀ P : G, smul 0 P = 0 := fun P => by
    have h := h_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have h_negL : ∀ (a : F) (P : G), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← h_addL, neg_add_cancel, h_zeroL]
  have hdkls : ∀ (x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r : F) (G_g : G),
      k1 * k1_inv = 1 → k2 * k2_inv = 1 →
      u1 + u2 = k1 * k2 → t1 + t2 = k1 * k2 * (x1 + x2) →
      smul ((m * u1 + r * t1) + (m * u2 + r * t2)) (smul (k1_inv * k2_inv) G_g) =
        smul m G_g + smul r (smul (x1 + x2) G_g) := by
    intro x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r G_g hk1 hk2 hu ht
    rw [← h_mul, ← h_mul, ← h_addL]
    congr 1
    calc ((m * u1 + r * t1) + (m * u2 + r * t2)) * (k1_inv * k2_inv)
        = (m * (u1 + u2) + r * (t1 + t2)) * (k1_inv * k2_inv) := by ring
      _ = (m * (k1 * k2) + r * (k1 * k2 * (x1 + x2))) * (k1_inv * k2_inv) := by rw [hu, ht]
      _ = (k1 * k1_inv) * (k2 * k2_inv) * (m + r * (x1 + x2)) := by ring
      _ = 1 * 1 * (m + r * (x1 + x2)) := by rw [hk1, hk2]
      _ = m + r * (x1 + x2) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro x1 x2 k1 k1_inv k2 k2_inv m r G_g hk1 hk2 Q R s2 s
    have hlin : smul s R = smul m G_g + smul r Q := by
      dsimp only [Q, R, s2, s]
      rw [← h_mul, ← h_mul, ← h_addL]
      congr 1
      calc k1_inv * (k2_inv * (m + r * (x1 * x2))) * (k1 * k2)
          = (k1 * k1_inv) * (k2 * k2_inv) * (m + r * (x1 * x2)) := by ring
        _ = 1 * 1 * (m + r * (x1 * x2)) := by rw [hk1, hk2]
        _ = m + r * (x1 * x2) := by ring
    refine ⟨hlin, ?_⟩
    rw [h_negR, h_negL, neg_neg, hlin]
  · intro x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r G_g hk1 hk2 hu ht Q R s1 s2
    exact hdkls x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r G_g hk1 hk2 hu ht
  · intro x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r δ G_g hk1 hk2 hu ht Q R s1 s2
    have hsplit : s1 + (s2 + δ) = (s1 + s2) + δ := by ring
    rw [hsplit, h_addL]
    have hbase := hdkls x1 x2 k1 k1_inv k2 k2_inv u1 u2 t1 t2 m r G_g hk1 hk2 hu ht
    dsimp only [Q, R, s1, s2]
    rw [hbase]
    abel

end B126G_2
