import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B110G_1

/-- `Boneh-Boyen-Shacham` (`BBS04`, CRYPTO 2004) Short Group Signatures:
    Linear-Encryption Opening, Blinded SDH Pairing & 5-Equation `Σ`-Protocol Completeness Theorem. -/
theorem bbs04_short_group_signatures
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P1 P2 : G1), smul1 a (P1 + P2) = smul1 a P1 + smul1 a P2)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q))
    (γ ξ1 ξ2 x α β : F) (G1_g H U V A : G1) (G2_g : G2)
    (hU : smul1 ξ1 U = H) (hV : smul1 ξ2 V = H)
    (hSDH : smul1 (γ + x) A = G1_g) :
    let W := smul2 γ G2_g
    let T1 := smul1 α U
    let T2 := smul1 β V
    let T3 := A + smul1 (α + β) H
    let δ1 := x * α
    let δ2 := x * β
    (T3 - smul1 ξ1 T1 - smul1 ξ2 T2 = A) ∧
    (e T3 W + smulT x (e T3 G2_g) - smulT (α + β) (e H W) - smulT (δ1 + δ2) (e H G2_g) =
      e G1_g G2_g) ∧
    (∀ (rα rβ rx r1 r2 c : F),
      let sα := rα + c * α
      let sβ := rβ + c * β
      let sx := rx + c * x
      let s1 := r1 + c * δ1
      let s2 := r2 + c * δ2
      smul1 sα U - smul1 c T1 = smul1 rα U ∧
      smul1 sβ V - smul1 c T2 = smul1 rβ V ∧
      smul1 sx T1 - smul1 s1 U = smul1 rx T1 - smul1 r1 U ∧
      smul1 sx T2 - smul1 s2 V = smul1 rx T2 - smul1 r2 V ∧
      smulT sx (e T3 G2_g) - smulT (sα + sβ) (e H W) - smulT (s1 + s2) (e H G2_g) +
        smulT c (e T3 W - e G1_g G2_g) =
        smulT rx (e T3 G2_g) - smulT (rα + rβ) (e H W) - smulT (r1 + r2) (e H G2_g)) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_negL : ∀ (a : F) (P : G1), smul1 (-a) P = -smul1 a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← h1_addL, neg_add_cancel, h1_zeroL]
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_negL : ∀ (a : F) (Z : GT), smulT (-a) Z = -smulT a Z := fun a Z => by
    apply eq_neg_of_add_eq_zero_left; rw [← hT_addL, neg_add_cancel, hT_zeroL]
  have hT_subR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 - Z2) = smulT a Z1 - smulT a Z2 := by
    intro a Z1 Z2
    have hnegR : smulT a (-Z2) = -smulT a Z2 := by
      apply eq_neg_of_add_eq_zero_left
      have h0 : smulT a 0 = 0 := by
        have h := hT_addR a 0 0; rw [add_zero] at h
        exact add_left_cancel (a := smulT a 0) (by rw [add_zero]; exact h.symm)
      rw [← hT_addR, neg_add_cancel, h0]
    rw [sub_eq_add_neg, hT_addR, hnegR, ← sub_eq_add_neg]
  intro W T1 T2 T3 δ1 δ2
  have hpair : e T3 W + smulT x (e T3 G2_g) - smulT (α + β) (e H W) - smulT (δ1 + δ2) (e H G2_g) =
      e G1_g G2_g := by
    dsimp only [T3, W, δ1, δ2]
    rw [he_addL A (smul1 (α + β) H), he_addL A (smul1 (α + β) H),
      he_smulL (α + β) H (smul2 γ G2_g), he_smulR γ A G2_g,
      he_smulL (α + β) H G2_g, hT_addR, ← hT_mul x (α + β), ← hSDH, he_smulL, hT_addL γ x (e A G2_g)]
    have h1 : x * (α + β) = x * α + x * β := by ring
    rw [h1]
    abel
  refine ⟨?_, hpair, ?_⟩
  · dsimp only [T1, T2, T3]
    rw [h1_addL, ← h1_mul ξ1 α U, mul_comm ξ1 α, h1_mul α ξ1 U, hU,
      ← h1_mul ξ2 β V, mul_comm ξ2 β, h1_mul β ξ2 V, hV]
    abel
  · intro rα rβ rx r1 r2 c sα sβ sx s1 s2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sα, T1]
      rw [h1_addL, ← h1_mul c α U]; abel
    · dsimp only [sβ, T2]
      rw [h1_addL, ← h1_mul c β V]; abel
    · dsimp only [sx, s1, T1, δ1]
      rw [h1_addL, h1_addL, ← h1_mul (c * x) α U]
      have hmul_eq : c * x * α = c * (x * α) := by ring
      rw [hmul_eq]; abel
    · dsimp only [sx, s2, T2, δ2]
      rw [h1_addL, h1_addL, ← h1_mul (c * x) β V]
      have hmul_eq : c * x * β = c * (x * β) := by ring
      rw [hmul_eq]; abel
    · dsimp only [sx, sα, sβ, s1, s2]
      have h1 : (rα + c * α) + (rβ + c * β) = (rα + rβ) + c * (α + β) := by ring
      have h2 : (r1 + c * δ1) + (r2 + c * δ2) = (r1 + r2) + c * (δ1 + δ2) := by ring
      rw [h1, h2, hT_addL rx (c * x), hT_addL (rα + rβ) (c * (α + β)),
        hT_addL (r1 + r2) (c * (δ1 + δ2)), ← hpair,
        hT_subR, hT_subR, hT_subR, hT_addR, ← hT_mul c x, ← hT_mul c (α + β), ← hT_mul c (δ1 + δ2)]
      abel

end B110G_1
