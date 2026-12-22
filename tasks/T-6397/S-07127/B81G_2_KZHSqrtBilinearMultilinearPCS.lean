import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B81G_2

def boolBit {F : Type*} [CommRing F] (idx b : ℕ) : F :=
  if (idx / 2 ^ b) % 2 = 1 then 1 else 0

def eqPoly {F : Type*} [CommRing F] (n : ℕ) (x y : ℕ → F) : F :=
  ∏ b ∈ Finset.range n, (x b * y b + (1 - x b) * (1 - y b))

def mleEval {F : Type*} [CommRing F] (n : ℕ) (f : ℕ → F) (r : ℕ → F) : F :=
  ∑ i ∈ Finset.range (2 ^ n), f i * eqPoly n (boolBit i) r

def concatPt {F : Type*} (m : ℕ) (rL rR : ℕ → F) (b : ℕ) : F :=
  if b < m then rL b else rR (b - m)

/-- `KZH` (2024) Square-Root Split-Exponent Bilinear Multilinear PCS Theorem:
    `O(√N)` Bilinear Tensor Compression, `(m+k)`-Variable Split MLE & Shifted-SRS Pairing Verification. -/
theorem kzh_sqrt_bilinear_multilinear_pcs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (powT : F → GT → GT) (e : G1 → G2 → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P Q : G1), smul1 a (P + Q) = smul1 a P + smul1 a Q)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (hT_add : ∀ (a b : F) (t : GT), powT (a + b) t = powT a t * powT b t)
    (hT_mulF : ∀ (a b : F) (t : GT), powT (a * b) t = powT a (powT b t))
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q * e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 * e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = powT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = powT a (e P Q)) :
    (∀ (m k : ℕ) (f s t : ℕ → F) (G1g : G1) (G2g : G2),
      let C := fun j => ∑ i ∈ Finset.range (2 ^ m), smul1 (f (i + 2 ^ m * j)) (smul1 (s i) G1g)
      let T := fun j => smul2 (t j) G2g
      (∏ j ∈ Finset.range (2 ^ k), e (C j) (T j)) =
        powT (∑ j ∈ Finset.range (2 ^ k), ∑ i ∈ Finset.range (2 ^ m), f (i + 2 ^ m * j) * s i * t j)
          (e G1g G2g)) ∧
    (∀ (m k : ℕ) (f rL rR : ℕ → F),
      let f' := fun i => ∑ j ∈ Finset.range (2 ^ k), f (i + 2 ^ m * j) * eqPoly k (boolBit j) rR
      (∑ i ∈ Finset.range (2 ^ m), f' i * eqPoly m (boolBit i) rL) =
        mleEval (m + k) f (concatPt m rL rR)) ∧
    (∀ (m k : ℕ) (f s rR : ℕ → F) (G1g : G1) (T : ℕ → G2) (U : G2),
      let C := fun j => ∑ i ∈ Finset.range (2 ^ m), smul1 (f (i + 2 ^ m * j)) (smul1 (s i) G1g)
      let f' := fun i => ∑ j ∈ Finset.range (2 ^ k), f (i + 2 ^ m * j) * eqPoly k (boolBit j) rR
      let D := ∑ j ∈ Finset.range (2 ^ k), smul1 (eqPoly k (boolBit j) rR) (C j)
      D = (∑ i ∈ Finset.range (2 ^ m), smul1 (f' i) (smul1 (s i) G1g)) ∧
      (∏ j ∈ Finset.range (2 ^ k), e (C j) (T j - smul2 (eqPoly k (boolBit j) rR) U)) =
        (∏ j ∈ Finset.range (2 ^ k), e (C j) (T j)) * (e D U)⁻¹) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_zeroR : ∀ c : F, smul1 c 0 = 0 := fun c => by
    have h := h1_addR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul1 c 0) (by rw [add_zero]; exact h.symm)
  have hT_zeroF : ∀ t : GT, powT 0 t = 1 := fun t => by
    have h := hT_add 0 0 t; rw [add_zero] at h
    exact mul_left_cancel (a := powT 0 t) (by rw [mul_one]; exact h.symm)
  have he_zeroL : ∀ Q : G2, e 0 Q = 1 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact mul_left_cancel (a := e 0 Q) (by rw [mul_one]; exact h.symm)
  have he_zeroR : ∀ P : G1, e P 0 = 1 := fun P => by
    have h := he_addR P 0 0; rw [add_zero] at h
    exact mul_left_cancel (a := e P 0) (by rw [mul_one]; exact h.symm)
  have he_negR : ∀ (P : G1) (Q : G2), e P (-Q) = (e P Q)⁻¹ := fun P Q => by
    apply eq_inv_of_mul_eq_one_left
    rw [← he_addR, neg_add_cancel, he_zeroR]
  have he_subR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 - Q2) = e P Q1 * (e P Q2)⁻¹ := fun P Q1 Q2 => by
    rw [sub_eq_add_neg, he_addR, he_negR]
  have h1_sumL : ∀ (N : ℕ) (a : ℕ → F) (P : G1),
      (∑ i ∈ Finset.range N, smul1 (a i) P) = smul1 (∑ i ∈ Finset.range N, a i) P := by
    intro N a P
    induction N with
    | zero => simp [h1_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← h1_addL]
  have h1_sumR : ∀ (N : ℕ) (c : F) (P : ℕ → G1),
      smul1 c (∑ i ∈ Finset.range N, P i) = ∑ i ∈ Finset.range N, smul1 c (P i) := by
    intro N c P
    induction N with
    | zero => simp [h1_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, h1_addR, ih]
  have he_sumL : ∀ (N : ℕ) (P : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range N, P i) Q = ∏ i ∈ Finset.range N, e (P i) Q := by
    intro N P Q
    induction N with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, he_addL, ih]
  have hprod_powT : ∀ (N : ℕ) (a : ℕ → F) (t : GT),
      (∏ i ∈ Finset.range N, powT (a i) t) = powT (∑ i ∈ Finset.range N, a i) t := by
    intro N a t
    induction N with
    | zero => simp [hT_zeroF]
    | succ k ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, ← hT_add]
  have hsum_commG : ∀ (A B : ℕ) (g : ℕ → ℕ → G1),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, g i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, g i j := by
    intro A B g
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hsum_commF : ∀ (A B : ℕ) (g : ℕ → ℕ → F),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, g i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, g i j := by
    intro A B g
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hsum_split : ∀ (M K : ℕ) (g : ℕ → F),
      (∑ idx ∈ Finset.range (M * K), g idx) =
      ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range M, g (i + M * j) := by
    intro M K g
    induction K with
    | zero => simp
    | succ K ih =>
      have hmk : M * (K + 1) = M * K + M := by ring
      rw [hmk, Finset.sum_range_add, Finset.sum_range_succ, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm]
  have hcomp : ∀ (m k : ℕ) (f s t : ℕ → F) (G1g : G1) (G2g : G2),
      let C := fun j => ∑ i ∈ Finset.range (2 ^ m), smul1 (f (i + 2 ^ m * j)) (smul1 (s i) G1g)
      let T := fun j => smul2 (t j) G2g
      (∏ j ∈ Finset.range (2 ^ k), e (C j) (T j)) =
        powT (∑ j ∈ Finset.range (2 ^ k), ∑ i ∈ Finset.range (2 ^ m), f (i + 2 ^ m * j) * s i * t j)
          (e G1g G2g) := by
    intro m k f s t G1g G2g C T
    rw [← hprod_powT]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [C, T]
    rw [he_sumL, ← hprod_powT]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [he_smulL, he_smulL, he_smulR, ← hT_mulF, ← hT_mulF]
  have htwo_pos : ∀ n : ℕ, 0 < 2 ^ n := fun n => by
    induction n with
    | zero => omega
    | succ n ih => rw [pow_succ]; omega
  have hsplit_mle : ∀ (m k : ℕ) (f rL rR : ℕ → F),
      let f' := fun i => ∑ j ∈ Finset.range (2 ^ k), f (i + 2 ^ m * j) * eqPoly k (boolBit j) rR
      (∑ i ∈ Finset.range (2 ^ m), f' i * eqPoly m (boolBit i) rL) =
        mleEval (m + k) f (concatPt m rL rR) := by
    intro m k f rL rR f'
    unfold mleEval
    rw [pow_add, hsum_split (2 ^ m) (2 ^ k), hsum_commF]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < 2 ^ m := Finset.mem_range.mp hi
    dsimp only [f']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq_split : eqPoly (m + k) (boolBit (i + 2 ^ m * j)) (concatPt m rL rR) =
        eqPoly m (boolBit i) rL * eqPoly k (boolBit j) rR := by
      unfold eqPoly
      rw [Finset.prod_range_add]
      congr 1
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hbm : b < m := Finset.mem_range.mp hb
        have hc : concatPt m rL rR b = rL b := by unfold concatPt; simp [hbm]
        have hbit : boolBit (F := F) (i + 2 ^ m * j) b = boolBit i b := by
          unfold boolBit
          have hpow : 2 ^ m = 2 ^ b * 2 ^ (m - b) := by rw [← pow_add]; congr 1; omega
          have hpos : 0 < 2 ^ b := htwo_pos b
          have hd : (i + 2 ^ m * j) / 2 ^ b = i / 2 ^ b + 2 ^ (m - b) * j := by
            rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ hpos]
          have hge1 : 1 ≤ m - b := by omega
          have heven : 2 ∣ 2 ^ (m - b) := by
            have : m - b = (m - b - 1) + 1 := by omega
            rw [this, pow_succ]; exact ⟨2 ^ (m - b - 1), by ring⟩
          obtain ⟨q2, hq2⟩ := heven
          have hmod : (i / 2 ^ b + 2 ^ (m - b) * j) % 2 = (i / 2 ^ b) % 2 := by
            rw [hq2, mul_assoc, Nat.add_mul_mod_self_left]
          rw [hd, hmod]
        rw [hc, hbit]
      · refine Finset.prod_congr rfl fun b _ => ?_
        have hnb : ¬(m + b < m) := by omega
        have hc : concatPt m rL rR (m + b) = rR b := by
          unfold concatPt; simp [hnb]
        have hbit : boolBit (F := F) (i + 2 ^ m * j) (m + b) = boolBit j b := by
          unfold boolBit
          have hpos : 0 < 2 ^ m := htwo_pos m
          have hd : (i + 2 ^ m * j) / 2 ^ (m + b) = j / 2 ^ b := by
            rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos,
                Nat.div_eq_of_lt him, zero_add]
          rw [hd]
        rw [hc, hbit]
    rw [heq_split]; ring
  have hopen : ∀ (m k : ℕ) (f s rR : ℕ → F) (G1g : G1) (T : ℕ → G2) (U : G2),
      let C := fun j => ∑ i ∈ Finset.range (2 ^ m), smul1 (f (i + 2 ^ m * j)) (smul1 (s i) G1g)
      let f' := fun i => ∑ j ∈ Finset.range (2 ^ k), f (i + 2 ^ m * j) * eqPoly k (boolBit j) rR
      let D := ∑ j ∈ Finset.range (2 ^ k), smul1 (eqPoly k (boolBit j) rR) (C j)
      D = (∑ i ∈ Finset.range (2 ^ m), smul1 (f' i) (smul1 (s i) G1g)) ∧
      (∏ j ∈ Finset.range (2 ^ k), e (C j) (T j - smul2 (eqPoly k (boolBit j) rR) U)) =
        (∏ j ∈ Finset.range (2 ^ k), e (C j) (T j)) * (e D U)⁻¹ := by
    intro m k f s rR G1g T U C f' D
    constructor
    · dsimp only [D, C, f']
      have hrew : (∑ j ∈ Finset.range (2 ^ k),
          smul1 (eqPoly k (boolBit j) rR) (∑ i ∈ Finset.range (2 ^ m), smul1 (f (i + 2 ^ m * j)) (smul1 (s i) G1g))) =
          ∑ j ∈ Finset.range (2 ^ k), ∑ i ∈ Finset.range (2 ^ m),
            smul1 (f (i + 2 ^ m * j) * eqPoly k (boolBit j) rR) (smul1 (s i) G1g) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h1_sumR]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← h1_mul, mul_comm]
      rw [hrew, hsum_commG]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1_sumL]
    · dsimp only [D]
      rw [he_sumL, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [he_subR, he_smulR, he_smulL]
  exact ⟨hcomp, hsplit_mle, hopen⟩

end B81G_2
