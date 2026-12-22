import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B79G_2

/-- `SNARKPack` (FC 2022) & `TIPP`/`MIPP` (ASIACRYPT 2021) Inner-Product Pairing Groth16 Aggregation Theorem:
    Arbitrary-`N` Groth16 Batching, `TIPP` `2m → m` Pairing Halving, `MIPP` `2m → m` MSM Folding & Soundness. -/
theorem snarkpack_tipp_mipp_groth16_aggregation
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (powT : F → GT → GT) (e : G1 → G2 → GT)
    (h1_one : ∀ P : G1, smul1 1 P = P)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P Q : G1), smul1 a (P + Q) = smul1 a P + smul1 a Q)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_one : ∀ t : GT, powT 1 t = t)
    (hT_add : ∀ (a b : F) (t : GT), powT (a + b) t = powT a t * powT b t)
    (hT_mulT : ∀ (a : F) (t1 t2 : GT), powT a (t1 * t2) = powT a t1 * powT a t2)
    (hT_mulF : ∀ (a b : F) (t : GT), powT (a * b) t = powT a (powT b t))
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q * e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 * e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = powT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = powT a (e P Q)) :
    (∀ (N : ℕ) (r : F) (A IC C : ℕ → G1) (B : ℕ → G2) (G2g G2d : G2) (Tab : GT),
      (∀ i, i < N → e (A i) (B i) = Tab * e (IC i) G2g * e (C i) G2d) →
      (∏ i ∈ Finset.range N, powT (r ^ i) (e (A i) (B i))) =
        powT (∑ i ∈ Finset.range N, r ^ i) Tab *
        e (∑ i ∈ Finset.range N, smul1 (r ^ i) (IC i)) G2g *
        e (∑ i ∈ Finset.range N, smul1 (r ^ i) (C i)) G2d) ∧
    (∀ (m : ℕ) (x x_inv : F) (A : ℕ → G1) (B : ℕ → G2), x * x_inv = 1 →
      let A' := fun i => A i + smul1 x (A (m + i))
      let B' := fun i => B i + smul2 x_inv (B (m + i))
      (∏ i ∈ Finset.range m, e (A' i) (B' i)) =
        (∏ i ∈ Finset.range (2 * m), e (A i) (B i)) *
        powT x (∏ i ∈ Finset.range m, e (A (m + i)) (B i)) *
        powT x_inv (∏ i ∈ Finset.range m, e (A i) (B (m + i)))) ∧
    (∀ (m : ℕ) (x x_inv : F) (w : ℕ → F) (C : ℕ → G1), x * x_inv = 1 →
      let w' := fun i => w i + x_inv * w (m + i)
      let C' := fun i => C i + smul1 x (C (m + i))
      (∑ i ∈ Finset.range m, smul1 (w' i) (C' i)) =
        (∑ i ∈ Finset.range (2 * m), smul1 (w i) (C i)) +
        smul1 x (∑ i ∈ Finset.range m, smul1 (w i) (C (m + i))) +
        smul1 x_inv (∑ i ∈ Finset.range m, smul1 (w (m + i)) (C i))) ∧
    (∀ (x1 x2 x3 xi1 xi2 xi3 d0 dL dR : F),
      x1 * xi1 = 1 → x2 * xi2 = 1 → x3 * xi3 = 1 →
      d0 + x1 * dL + xi1 * dR = 0 →
      d0 + x2 * dL + xi2 * dR = 0 →
      d0 + x3 * dL + xi3 * dR = 0 →
      let V := (x1 - x2) * (x2 - x3) * (x3 - x1)
      V * dL = 0 ∧ V * dR = 0 ∧ V * d0 = 0) := by
  have h1_zeroR : ∀ (a : F), smul1 a 0 = 0 := fun a => by
    have h := h1_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul1 a 0) (by rw [add_zero]; exact h.symm)
  have hT_zeroF : ∀ (t : GT), powT 0 t = 1 := fun t => by
    have h := hT_add 0 0 t; rw [add_zero] at h
    exact mul_left_cancel (a := powT 0 t) (by rw [mul_one]; exact h.symm)
  have hT_oneT : ∀ (a : F), powT a 1 = 1 := fun a => by
    have h := hT_mulT a 1 1; rw [mul_one] at h
    exact mul_left_cancel (a := powT a 1) (by rw [mul_one]; exact h.symm)
  have he_zeroL : ∀ (Q : G2), e 0 Q = 1 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact mul_left_cancel (a := e 0 Q) (by rw [mul_one]; exact h.symm)
  have hprod_powT : ∀ (N : ℕ) (a : ℕ → F) (t : GT),
      (∏ i ∈ Finset.range N, powT (a i) t) = powT (∑ i ∈ Finset.range N, a i) t := by
    intro N a t
    induction N with
    | zero => simp [hT_zeroF]
    | succ k ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, ← hT_add]
  have hpowT_prod : ∀ (N : ℕ) (c : F) (f : ℕ → GT),
      powT c (∏ i ∈ Finset.range N, f i) = ∏ i ∈ Finset.range N, powT c (f i) := by
    intro N c f
    induction N with
    | zero => simp [hT_oneT]
    | succ k ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, hT_mulT, ih]
  have he_sumL : ∀ (N : ℕ) (P : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range N, P i) Q = ∏ i ∈ Finset.range N, e (P i) Q := by
    intro N P Q
    induction N with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, he_addL, ih]
  have h1_sumR : ∀ (N : ℕ) (c : F) (P : ℕ → G1),
      smul1 c (∑ i ∈ Finset.range N, P i) = ∑ i ∈ Finset.range N, smul1 c (P i) := by
    intro N c P
    induction N with
    | zero => simp [h1_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, h1_addR, ih]
  have hgroth : ∀ (N : ℕ) (r : F) (A IC C : ℕ → G1) (B : ℕ → G2) (G2g G2d : G2) (Tab : GT),
      (∀ i, i < N → e (A i) (B i) = Tab * e (IC i) G2g * e (C i) G2d) →
      (∏ i ∈ Finset.range N, powT (r ^ i) (e (A i) (B i))) =
        powT (∑ i ∈ Finset.range N, r ^ i) Tab *
        e (∑ i ∈ Finset.range N, smul1 (r ^ i) (IC i)) G2g *
        e (∑ i ∈ Finset.range N, smul1 (r ^ i) (C i)) G2d := by
    intro N r A IC C B G2g G2d Tab hgr
    rw [← hprod_powT, he_sumL, he_sumL, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hgr i (Finset.mem_range.mp hi), hT_mulT, hT_mulT, he_smulL, he_smulL]
  have htipp : ∀ (m : ℕ) (x x_inv : F) (A : ℕ → G1) (B : ℕ → G2), x * x_inv = 1 →
      let A' := fun i => A i + smul1 x (A (m + i))
      let B' := fun i => B i + smul2 x_inv (B (m + i))
      (∏ i ∈ Finset.range m, e (A' i) (B' i)) =
        (∏ i ∈ Finset.range (2 * m), e (A i) (B i)) *
        powT x (∏ i ∈ Finset.range m, e (A (m + i)) (B i)) *
        powT x_inv (∏ i ∈ Finset.range m, e (A i) (B (m + i))) := by
    intro m x x_inv A B hxinv A' B'
    have h2m : 2 * m = m + m := by omega
    rw [h2m, Finset.prod_range_add, hpowT_prod, hpowT_prod,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [A', B']
    rw [he_addL, he_addR, he_addR, he_smulL, he_smulR, he_smulL, he_smulR,
        ← hT_mulF, hxinv, hT_one]
    ac_rfl
  have hmipp : ∀ (m : ℕ) (x x_inv : F) (w : ℕ → F) (C : ℕ → G1), x * x_inv = 1 →
      let w' := fun i => w i + x_inv * w (m + i)
      let C' := fun i => C i + smul1 x (C (m + i))
      (∑ i ∈ Finset.range m, smul1 (w' i) (C' i)) =
        (∑ i ∈ Finset.range (2 * m), smul1 (w i) (C i)) +
        smul1 x (∑ i ∈ Finset.range m, smul1 (w i) (C (m + i))) +
        smul1 x_inv (∑ i ∈ Finset.range m, smul1 (w (m + i)) (C i)) := by
    intro m x x_inv w C hxinv w' C'
    have h2m : 2 * m = m + m := by omega
    rw [h2m, Finset.sum_range_add, h1_sumR, h1_sumR,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w', C']
    rw [h1_addR, h1_addL, h1_addL, ← h1_mul, ← h1_mul, ← h1_mul, ← h1_mul]
    have c1 : w i * x = x * w i := by ring
    have c2 : x_inv * w (m + i) * x = w (m + i) := by
      calc x_inv * w (m + i) * x = (x * x_inv) * w (m + i) := by ring
        _ = w (m + i) := by rw [hxinv, one_mul]
    rw [c1, c2]; abel
  have hvand : ∀ (x1 x2 x3 xi1 xi2 xi3 d0 dL dR : F),
      x1 * xi1 = 1 → x2 * xi2 = 1 → x3 * xi3 = 1 →
      d0 + x1 * dL + xi1 * dR = 0 →
      d0 + x2 * dL + xi2 * dR = 0 →
      d0 + x3 * dL + xi3 * dR = 0 →
      let V := (x1 - x2) * (x2 - x3) * (x3 - x1)
      V * dL = 0 ∧ V * dR = 0 ∧ V * d0 = 0 := by
    intro x1 x2 x3 xi1 xi2 xi3 d0 dL dR h1 h2 h3 e1 e2 e3
    have q1 : x1 * d0 + x1 ^ 2 * dL + dR = 0 := by
      calc x1 * d0 + x1 ^ 2 * dL + dR = x1 * (d0 + x1 * dL + xi1 * dR) - dR * (x1 * xi1 - 1) := by ring
        _ = 0 := by rw [e1, h1]; ring
    have q2 : x2 * d0 + x2 ^ 2 * dL + dR = 0 := by
      calc x2 * d0 + x2 ^ 2 * dL + dR = x2 * (d0 + x2 * dL + xi2 * dR) - dR * (x2 * xi2 - 1) := by ring
        _ = 0 := by rw [e2, h2]; ring
    have q3 : x3 * d0 + x3 ^ 2 * dL + dR = 0 := by
      calc x3 * d0 + x3 ^ 2 * dL + dR = x3 * (d0 + x3 * dL + xi3 * dR) - dR * (x3 * xi3 - 1) := by ring
        _ = 0 := by rw [e3, h3]; ring
    refine ⟨?_, ?_, ?_⟩
    · calc (x1 - x2) * (x2 - x3) * (x3 - x1) * dL
          = -((x2 - x3) * (x1 * d0 + x1 ^ 2 * dL + dR) +
              (x3 - x1) * (x2 * d0 + x2 ^ 2 * dL + dR) +
              (x1 - x2) * (x3 * d0 + x3 ^ 2 * dL + dR)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (x1 - x2) * (x2 - x3) * (x3 - x1) * dR
          = -(x2 * x3 * (x2 - x3) * (x1 * d0 + x1 ^ 2 * dL + dR) +
              x3 * x1 * (x3 - x1) * (x2 * d0 + x2 ^ 2 * dL + dR) +
              x1 * x2 * (x1 - x2) * (x3 * d0 + x3 ^ 2 * dL + dR)) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
    · calc (x1 - x2) * (x2 - x3) * (x3 - x1) * d0
          = (x2 ^ 2 - x3 ^ 2) * (x1 * d0 + x1 ^ 2 * dL + dR) +
            (x3 ^ 2 - x1 ^ 2) * (x2 * d0 + x2 ^ 2 * dL + dR) +
            (x1 ^ 2 - x2 ^ 2) * (x3 * d0 + x3 ^ 2 * dL + dR) := by ring
        _ = 0 := by rw [q1, q2, q3]; ring
  exact ⟨hgroth, htipp, hmipp, hvand⟩

end B79G_2
