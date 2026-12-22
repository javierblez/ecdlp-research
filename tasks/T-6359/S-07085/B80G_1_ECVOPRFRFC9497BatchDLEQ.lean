import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B80G_1

/-- `EC-VOPRF` (RFC 9497) Blinded-DL Verifiable Oblivious PRF & Arbitrary-`m` Batch `CompositeDLEQ` Theorem:
    Blinded Unblinding, Cross-Blinding Equivalence, Batch DLEQ Completeness & 2-Transcript Soundness. -/
theorem ec_voprf_rfc9497_batch_dleq
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (h1 : ∀ P : Gp, smul 1 P = P)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (k r r_inv : F) (P : Gp), r * r_inv = 1 → smul r_inv (smul k (smul r P)) = smul k P) ∧
    (∀ (k r1 r1_inv r2 : F) (P : Gp), r1 * r1_inv = 1 →
      smul (r2 * r1_inv) (smul k (smul r1 P)) = smul k (smul r2 P)) ∧
    (∀ (m : ℕ) (k t c : F) (d : ℕ → F) (G : Gp) (M Z : ℕ → Gp),
      (∀ i, i < m → Z i = smul k (M i)) →
      let Y := smul k G
      let M_agg := ∑ i ∈ Finset.range m, smul (d i) (M i)
      let Z_agg := ∑ i ∈ Finset.range m, smul (d i) (Z i)
      let s := t + c * k
      Z_agg = smul k M_agg ∧
      smul s G - smul c Y = smul t G ∧
      smul s M_agg - smul c Z_agg = smul t M_agg) ∧
    (∀ (c1 c2 s1 s2 cinv : F) (G Y M_agg Z_agg t2 t3 : Gp),
      (c1 - c2) * cinv = 1 →
      smul s1 G - smul c1 Y = t2 → smul s2 G - smul c2 Y = t2 →
      smul s1 M_agg - smul c1 Z_agg = t3 → smul s2 M_agg - smul c2 Z_agg = t3 →
      let k_ext := (s1 - s2) * cinv
      Y = smul k_ext G ∧ Z_agg = smul k_ext M_agg) := by
  have hzeroR : ∀ (a : F), smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul a P - smul b P = smul (a - b) P := fun a b P => by
    rw [sub_eq_add_neg, sub_eq_add_neg, haddL, hnegL]
  have hsumR : ∀ (m : ℕ) (a : F) (P : ℕ → Gp),
      smul a (∑ i ∈ Finset.range m, P i) = ∑ i ∈ Finset.range m, smul a (P i) := by
    intro m a P
    induction m with
    | zero => simp [hzeroR]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hunblind : ∀ (k r r_inv : F) (P : Gp), r * r_inv = 1 → smul r_inv (smul k (smul r P)) = smul k P := by
    intro k r r_inv P hinv
    rw [← hmul, ← hmul]
    have hc : r_inv * k * r = k := by
      calc r_inv * k * r = (r * r_inv) * k := by ring
        _ = k := by rw [hinv, one_mul]
    rw [hc]
  have hrerand : ∀ (k r1 r1_inv r2 : F) (P : Gp), r1 * r1_inv = 1 →
      smul (r2 * r1_inv) (smul k (smul r1 P)) = smul k (smul r2 P) := by
    intro k r1 r1_inv r2 P hinv
    rw [← hmul, ← hmul, ← hmul]
    have hc : r2 * r1_inv * k * r1 = k * r2 := by
      calc r2 * r1_inv * k * r1 = (r1 * r1_inv) * (k * r2) := by ring
        _ = k * r2 := by rw [hinv, one_mul]
    rw [hc]
  have hbatch : ∀ (m : ℕ) (k t c : F) (d : ℕ → F) (G : Gp) (M Z : ℕ → Gp),
      (∀ i, i < m → Z i = smul k (M i)) →
      let Y := smul k G
      let M_agg := ∑ i ∈ Finset.range m, smul (d i) (M i)
      let Z_agg := ∑ i ∈ Finset.range m, smul (d i) (Z i)
      let s := t + c * k
      Z_agg = smul k M_agg ∧
      smul s G - smul c Y = smul t G ∧
      smul s M_agg - smul c Z_agg = smul t M_agg := by
    intro m k t c d G M Z hZ Y M_agg Z_agg s
    have hZagg : Z_agg = smul k M_agg := by
      dsimp only [Z_agg, M_agg]
      rw [hsumR]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hZ i (Finset.mem_range.mp hi), ← hmul, ← hmul, mul_comm (d i) k]
    refine ⟨hZagg, ?_, ?_⟩
    · dsimp only [s, Y]
      rw [← hmul, hsubL]
      congr 1; ring
    · dsimp only [s]
      rw [hZagg, ← hmul, hsubL]
      congr 1; ring
  have hsound : ∀ (c1 c2 s1 s2 cinv : F) (G Y M_agg Z_agg t2 t3 : Gp),
      (c1 - c2) * cinv = 1 →
      smul s1 G - smul c1 Y = t2 → smul s2 G - smul c2 Y = t2 →
      smul s1 M_agg - smul c1 Z_agg = t3 → smul s2 M_agg - smul c2 Z_agg = t3 →
      let k_ext := (s1 - s2) * cinv
      Y = smul k_ext G ∧ Z_agg = smul k_ext M_agg := by
    intro c1 c2 s1 s2 cinv G Y M_agg Z_agg t2 t3 hinv ht2a ht2b ht3a ht3b k_ext
    have hpair : ∀ (A B T : Gp), smul s1 A - smul c1 B = T → smul s2 A - smul c2 B = T →
        B = smul k_ext A := by
      intro A B T ha hb
      have hdiff : smul (c1 - c2) B = smul (s1 - s2) A := by
        rw [← hsubL, ← hsubL]
        calc smul c1 B - smul c2 B = (smul s1 A - (smul s1 A - smul c1 B)) - (smul s2 A - (smul s2 A - smul c2 B)) := by abel
          _ = (smul s1 A - T) - (smul s2 A - T) := by rw [ha, hb]
          _ = smul s1 A - smul s2 A := by abel
      have hmul_eq := congrArg (smul cinv) hdiff
      rw [← hmul, ← hmul] at hmul_eq
      have hL : cinv * (c1 - c2) = 1 := by rw [mul_comm]; exact hinv
      have hR : cinv * (s1 - s2) = k_ext := by dsimp only [k_ext]; ring
      rw [hL, h1, hR] at hmul_eq
      exact hmul_eq
    exact ⟨hpair G Y t2 ht2a ht2b, hpair M_agg Z_agg t3 ht3a ht3b⟩
  exact ⟨hunblind, hrerand, hbatch, hsound⟩

end B80G_1
