import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B99G_1

/-- `Pointproofs` (CCS 2020) Pairing Subvector Commitments: Single-Index Opening, Same-Commitment
    Subvector Aggregation, Cross-Commitment Aggregation & Constant-Time Homomorphic Update Theorem. -/
theorem pointproofs_subvector_commitment_pairing
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 + e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q))
    (n : ℕ) (α : F) (G1_g : G1) (G2_g : G2) :
    let Z := smulT (α ^ (n + 1)) (e G1_g G2_g)
    let C := fun (m : ℕ → F) => ∑ j ∈ Finset.range n, smul1 (m j * α ^ (j + 1)) G1_g
    let π := fun (m : ℕ → F) (i : ℕ) =>
      ∑ j ∈ (Finset.range n).erase i, smul1 (m j * α ^ (j + 1 + (n - i))) G1_g
    (∀ (m : ℕ → F) (i : ℕ), i < n →
      e (C m) (smul2 (α ^ (n - i)) G2_g) = e (π m i) G2_g + smulT (m i) Z) ∧
    (∀ (m t : ℕ → F) (S : Finset ℕ), (∀ i ∈ S, i < n) →
      e (C m) (∑ i ∈ S, smul2 (t i * α ^ (n - i)) G2_g) =
        e (∑ i ∈ S, smul1 (t i) (π m i)) G2_g + smulT (∑ i ∈ S, t i * m i) Z) ∧
    (∀ (L : ℕ) (ms : ℕ → ℕ → F) (ts : ℕ → ℕ → F) (rs : ℕ → F) (Ss : ℕ → Finset ℕ),
      (∀ k < L, ∀ i ∈ Ss k, i < n) →
      (∑ k ∈ Finset.range L, e (C (ms k)) (∑ i ∈ Ss k, smul2 (rs k * ts k i * α ^ (n - i)) G2_g)) =
        e (∑ k ∈ Finset.range L, ∑ i ∈ Ss k, smul1 (rs k * ts k i) (π (ms k) i)) G2_g +
        smulT (∑ k ∈ Finset.range L, ∑ i ∈ Ss k, rs k * ts k i * ms k i) Z) ∧
    (∀ (m : ℕ → F) (i : ℕ) (δ : F), i < n →
      let m' := fun j => if j = i then m j + δ else m j
      C m' = C m + smul1 (δ * α ^ (i + 1)) G1_g ∧
      π m' i = π m i ∧
      ∀ k < n, k ≠ i → π m' k = π m k + smul1 (δ * α ^ (i + 1 + (n - k))) G1_g) := by
  intro Z C π
  have hT_zeroL : ∀ W : GT, smulT 0 W = 0 := fun W => by
    have h := hT_addL 0 0 W; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 W) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (S : Finset ℕ) (f : ℕ → F) (W : GT),
      (∑ i ∈ S, smulT (f i) W) = smulT (∑ i ∈ S, f i) W := by
    intro S f W
    induction S using Finset.induction_on with
    | empty => simp [hT_zeroL]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, ← hT_addL]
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
  have hsingle : ∀ (m : ℕ → F) (i : ℕ), i < n →
      e (C m) (smul2 (α ^ (n - i)) G2_g) = e (π m i) G2_g + smulT (m i) Z := by
    intro m i hi
    have hi_mem : i ∈ Finset.range n := Finset.mem_range.mpr hi
    dsimp only [C, π, Z]
    rw [he_sumL, he_sumL]
    have hterm : ∀ j, e (smul1 (m j * α ^ (j + 1)) G1_g) (smul2 (α ^ (n - i)) G2_g) =
        smulT (m j * α ^ (j + 1 + (n - i))) (e G1_g G2_g) := fun j => by
      rw [he_smulL, he_smulR, ← hT_mul, pow_add]; congr 1; ring
    have hrhs : ∀ j, e (smul1 (m j * α ^ (j + 1 + (n - i))) G1_g) G2_g =
        smulT (m j * α ^ (j + 1 + (n - i))) (e G1_g G2_g) := fun j => he_smulL _ G1_g G2_g
    calc ∑ j ∈ Finset.range n, e (smul1 (m j * α ^ (j + 1)) G1_g) (smul2 (α ^ (n - i)) G2_g)
        = ∑ j ∈ Finset.range n, smulT (m j * α ^ (j + 1 + (n - i))) (e G1_g G2_g) :=
          Finset.sum_congr rfl fun j _ => hterm j
      _ = smulT (m i * α ^ (i + 1 + (n - i))) (e G1_g G2_g) +
          ∑ j ∈ (Finset.range n).erase i, smulT (m j * α ^ (j + 1 + (n - i))) (e G1_g G2_g) :=
          (Finset.add_sum_erase _ _ hi_mem).symm
      _ = (∑ j ∈ (Finset.range n).erase i, e (smul1 (m j * α ^ (j + 1 + (n - i))) G1_g) G2_g) +
          smulT (m i) (smulT (α ^ (n + 1)) (e G1_g G2_g)) := by
          have hexp : i + 1 + (n - i) = n + 1 := by omega
          rw [hexp, ← hT_mul, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (hrhs j).symm
  have hsubvec : ∀ (m t : ℕ → F) (S : Finset ℕ), (∀ i ∈ S, i < n) →
      e (C m) (∑ i ∈ S, smul2 (t i * α ^ (n - i)) G2_g) =
        e (∑ i ∈ S, smul1 (t i) (π m i)) G2_g + smulT (∑ i ∈ S, t i * m i) Z := by
    intro m t S hS
    rw [he_sumR, he_sumL, ← hT_sumL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h2_mul, he_smulR, hsingle m i (hS i hi), hT_addR, he_smulL, ← hT_mul]
  refine ⟨hsingle, hsubvec, ?_, ?_⟩
  · intro L ms ts rs Ss hSs
    rw [he_sumL, ← hT_sumL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact hsubvec (ms k) (fun i => rs k * ts k i) (Ss k) (hSs k (Finset.mem_range.mp hk))
  · intro m i δ hi m'
    have hi_mem : i ∈ Finset.range n := Finset.mem_range.mpr hi
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [C, m']
      rw [← Finset.add_sum_erase (Finset.range n) _ hi_mem,
        ← Finset.add_sum_erase (Finset.range n) (fun j => smul1 (m j * α ^ (j + 1)) G1_g) hi_mem]
      have hrest : ∑ j ∈ (Finset.range n).erase i,
          smul1 ((if j = i then m j + δ else m j) * α ^ (j + 1)) G1_g =
          ∑ j ∈ (Finset.range n).erase i, smul1 (m j * α ^ (j + 1)) G1_g :=
        Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
      rw [if_pos rfl, hrest, add_mul, h1_addL]; abel
    · dsimp only [π, m']
      exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
    · intro k hk hki
      have hi_ek : i ∈ (Finset.range n).erase k := Finset.mem_erase.mpr ⟨hki.symm, hi_mem⟩
      dsimp only [π, m']
      rw [← Finset.add_sum_erase ((Finset.range n).erase k) _ hi_ek,
        ← Finset.add_sum_erase ((Finset.range n).erase k)
          (fun j => smul1 (m j * α ^ (j + 1 + (n - k))) G1_g) hi_ek]
      have hrest : ∑ j ∈ ((Finset.range n).erase k).erase i,
          smul1 ((if j = i then m j + δ else m j) * α ^ (j + 1 + (n - k))) G1_g =
          ∑ j ∈ ((Finset.range n).erase k).erase i, smul1 (m j * α ^ (j + 1 + (n - k))) G1_g :=
        Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
      rw [if_pos rfl, hrest, add_mul, h1_addL]; abel

end B99G_1
