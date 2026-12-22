import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B98G_1

/-- `BGW05` (CRYPTO 2005) Constant-Size Pairing Broadcast Encryption: Authorized Decryption Completeness,
    Homomorphic Header Re-Randomization & Unauthorized-User Null Cancellation Theorem. -/
theorem bgw05_broadcast_encryption_pairing
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 + e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (n : ℕ) (S : Finset ℕ) (i : ℕ) (α γ t : F) (G1_g : G1) (G2_g : G2),
      (∀ j ∈ S, j ≤ n) → i ∈ S →
      let C0 := smul2 t G2_g
      let C1 := smul2 t (smul2 γ G2_g + ∑ j ∈ S, smul2 (α ^ (n - j)) G2_g)
      let di := smul1 (γ * α ^ i) G1_g
      let Pi := ∑ j ∈ S.erase i, smul1 (α ^ (i + (n - j))) G1_g
      let K := smulT (t * α ^ n) (e G1_g G2_g)
      e (smul1 (α ^ i) G1_g) C1 - e (di + Pi) C0 = K) ∧
    (∀ (n : ℕ) (S : Finset ℕ) (α γ t1 t2 : F) (G1_g : G1) (G2_g : G2),
      let H_S := smul2 γ G2_g + ∑ j ∈ S, smul2 (α ^ (n - j)) G2_g
      smul2 t1 G2_g + smul2 t2 G2_g = smul2 (t1 + t2) G2_g ∧
      smul2 t1 H_S + smul2 t2 H_S = smul2 (t1 + t2) H_S ∧
      smulT (t1 * α ^ n) (e G1_g G2_g) + smulT (t2 * α ^ n) (e G1_g G2_g) =
        smulT ((t1 + t2) * α ^ n) (e G1_g G2_g)) ∧
    (∀ (n : ℕ) (S : Finset ℕ) (u : ℕ) (α γ t : F) (G1_g : G1) (G2_g : G2),
      let C0 := smul2 t G2_g
      let C1 := smul2 t (smul2 γ G2_g + ∑ j ∈ S, smul2 (α ^ (n - j)) G2_g)
      let du := smul1 (γ * α ^ u) G1_g
      let Pu := ∑ j ∈ S, smul1 (α ^ (u + (n - j))) G1_g
      e (smul1 (α ^ u) G1_g) C1 - e (du + Pu) C0 = 0) := by
  have hT_zeroR : ∀ (a : F), smulT a 0 = 0 := fun a => by
    have h := hT_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smulT a 0) (by rw [add_zero]; exact h.symm)
  have hT_sumR : ∀ (a : F) (S : Finset ℕ) (f : ℕ → GT),
      smulT a (∑ j ∈ S, f j) = ∑ j ∈ S, smulT a (f j) := by
    intro a S f
    induction S using Finset.induction_on with
    | empty => simp [hT_zeroR]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hT_addR, ih]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_zeroR : ∀ P : G1, e P 0 = 0 := fun P => by
    have h := he_addR P 0 0; rw [add_zero] at h
    exact add_left_cancel (a := e P 0) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (S : Finset ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ j ∈ S, f j) Q = ∑ j ∈ S, e (f j) Q := by
    intro S f Q
    induction S using Finset.induction_on with
    | empty => simp [he_zeroL]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, he_addL, ih]
  have he_sumR : ∀ (S : Finset ℕ) (P : G1) (g : ℕ → G2),
      e P (∑ j ∈ S, g j) = ∑ j ∈ S, e P (g j) := by
    intro S P g
    induction S using Finset.induction_on with
    | empty => simp [he_zeroR]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, he_addR, ih]
  have hexpand_hdr : ∀ (n : ℕ) (S : Finset ℕ) (u : ℕ) (α γ t : F) (G1_g : G1) (G2_g : G2),
      e (smul1 (α ^ u) G1_g) (smul2 t (smul2 γ G2_g + ∑ j ∈ S, smul2 (α ^ (n - j)) G2_g)) =
        smulT (t * (γ * α ^ u)) (e G1_g G2_g) +
        ∑ j ∈ S, smulT (t * α ^ (u + (n - j))) (e G1_g G2_g) := by
    intro n S u α γ t G1_g G2_g
    rw [he_smulR, he_addR, he_sumR, hT_addR, hT_sumR]
    congr 1
    · rw [he_smulL, he_smulR, ← hT_mul, ← hT_mul]; congr 1; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_smulL, he_smulR, ← hT_mul, ← hT_mul, pow_add]; congr 1; ring
  have hexpand_usr : ∀ (n : ℕ) (T : Finset ℕ) (u : ℕ) (α γ t : F) (G1_g : G1) (G2_g : G2),
      e (smul1 (γ * α ^ u) G1_g + ∑ j ∈ T, smul1 (α ^ (u + (n - j))) G1_g) (smul2 t G2_g) =
        smulT (t * (γ * α ^ u)) (e G1_g G2_g) +
        ∑ j ∈ T, smulT (t * α ^ (u + (n - j))) (e G1_g G2_g) := by
    intro n T u α γ t G1_g G2_g
    rw [he_smulR, he_addL, he_sumL, hT_addR, hT_sumR]
    congr 1
    · rw [he_smulL, ← hT_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_smulL, ← hT_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro n S i α γ t G1_g G2_g hS hi C0 C1 di Pi K
    dsimp only [C0, C1, di, Pi, K]
    rw [hexpand_hdr, hexpand_usr]
    rw [← Finset.add_sum_erase S (fun j => smulT (t * α ^ (i + (n - j))) (e G1_g G2_g)) hi]
    have hni : i + (n - i) = n := Nat.add_sub_of_le (hS i hi)
    rw [hni]
    abel
  · intro n S α γ t1 t2 G1_g G2_g H_S
    refine ⟨(h2_addL t1 t2 G2_g).symm, (h2_addL t1 t2 H_S).symm, ?_⟩
    rw [← hT_addL]; congr 1; ring
  · intro n S u α γ t G1_g G2_g C0 C1 du Pu
    dsimp only [C0, C1, du, Pu]
    rw [hexpand_hdr, hexpand_usr, sub_self]

end B98G_1
