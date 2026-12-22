import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B82G_2

def boolBit {F : Type*} [CommRing F] (idx b : ℕ) : F :=
  if (idx / 2 ^ b) % 2 = 1 then 1 else 0

def eqPoly {F : Type*} [CommRing F] (n : ℕ) (x y : ℕ → F) : F :=
  ∏ b ∈ Finset.range n, (x b * y b + (1 - x b) * (1 - y b))

def mleEval {F : Type*} [CommRing F] (n : ℕ) (f : ℕ → F) (r : ℕ → F) : F :=
  ∑ i ∈ Finset.range (2 ^ n), f i * eqPoly n (boolBit i) r

def concatPt {F : Type*} (m : ℕ) (rL rR : ℕ → F) (b : ℕ) : F :=
  if b < m then rL b else rR (b - m)

def pedCom {F Gp : Type*} [CommRing F] [AddCommGroup Gp] (smul : F → Gp → Gp)
    (M : ℕ) (G : ℕ → Gp) (H : Gp) (v : ℕ → F) (r : F) : Gp :=
  (∑ i ∈ Finset.range M, smul (v i) (G i)) + smul r H

/-- `Hyrax` (Wahby et al., IEEE S&P 2018) Transparent Square-Root Multilinear Pedersen PCS Theorem:
    Row-Folded Pedersen Homomorphism, Split MLE Recovery & Blinded `DotProd` Completeness/Soundness. -/
theorem hyrax_sqrt_pedersen_multilinear_pcs
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (h1 : ∀ P : Gp, smul 1 P = P)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (m k : ℕ) (f r rR : ℕ → F) (G : ℕ → Gp) (H : Gp),
      let L := fun j => eqPoly k (boolBit j) rR
      let C := fun j => pedCom smul (2 ^ m) G H (fun i => f (i + 2 ^ m * j)) (r j)
      let v := fun i => ∑ j ∈ Finset.range (2 ^ k), L j * f (i + 2 ^ m * j)
      let r_fold := ∑ j ∈ Finset.range (2 ^ k), L j * r j
      (∑ j ∈ Finset.range (2 ^ k), smul (L j) (C j)) = pedCom smul (2 ^ m) G H v r_fold) ∧
    (∀ (m k : ℕ) (f rL rR : ℕ → F),
      let v := fun i => ∑ j ∈ Finset.range (2 ^ k), eqPoly k (boolBit j) rR * f (i + 2 ^ m * j)
      (∑ i ∈ Finset.range (2 ^ m), v i * eqPoly m (boolBit i) rL) =
        mleEval (m + k) f (concatPt m rL rR)) ∧
    (∀ (M : ℕ) (c r_fold s r_d s_d : F) (v R d : ℕ → F) (G : ℕ → Gp) (G0 H : Gp),
      let C_fold := pedCom smul M G H v r_fold
      let C_y := smul (∑ i ∈ Finset.range M, v i * R i) G0 + smul s H
      let A := pedCom smul M G H d r_d
      let B := smul (∑ i ∈ Finset.range M, d i * R i) G0 + smul s_d H
      let z := fun i => c * v i + d i
      let z_r := c * r_fold + r_d
      let z_s := c * s + s_d
      pedCom smul M G H z z_r = smul c C_fold + A ∧
      smul (∑ i ∈ Finset.range M, z i * R i) G0 + smul z_s H = smul c C_y + B) ∧
    (∀ (M : ℕ) (c1 c2 cinv zr1 zr2 zs1 zs2 : F) (R z1 z2 : ℕ → F) (G : ℕ → Gp) (G0 H C_fold C_y A B : Gp),
      (c1 - c2) * cinv = 1 →
      pedCom smul M G H z1 zr1 = smul c1 C_fold + A →
      pedCom smul M G H z2 zr2 = smul c2 C_fold + A →
      smul (∑ i ∈ Finset.range M, z1 i * R i) G0 + smul zs1 H = smul c1 C_y + B →
      smul (∑ i ∈ Finset.range M, z2 i * R i) G0 + smul zs2 H = smul c2 C_y + B →
      let v_ext := fun i => (z1 i - z2 i) * cinv
      let r_ext := (zr1 - zr2) * cinv
      let s_ext := (zs1 - zs2) * cinv
      C_fold = pedCom smul M G H v_ext r_ext ∧
      C_y = smul (∑ i ∈ Finset.range M, v_ext i * R i) G0 + smul s_ext H) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ c : F, smul c 0 = 0 := fun c => by
    have h := haddR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul c 0) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (c : F) (P : Gp), smul (-c) P = -smul c P := fun c P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul a P - smul b P = smul (a - b) P := fun a b P => by
    rw [sub_eq_add_neg, sub_eq_add_neg, haddL, hnegL]
  have hnegR : ∀ (c : F) (P : Gp), smul c (-P) = -smul c P := fun c P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddR, neg_add_cancel, hzeroR]
  have hsubR : ∀ (c : F) (P Q : Gp), smul c (P - Q) = smul c P - smul c Q := fun c P Q => by
    rw [sub_eq_add_neg, sub_eq_add_neg, haddR, hnegR]
  have hsumL : ∀ (N : ℕ) (a : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range N, smul (a i) P) = smul (∑ i ∈ Finset.range N, a i) P := by
    intro N a P
    induction N with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (N : ℕ) (c : F) (P : ℕ → Gp),
      smul c (∑ i ∈ Finset.range N, P i) = ∑ i ∈ Finset.range N, smul c (P i) := by
    intro N c P
    induction N with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hsum_commG : ∀ (A B : ℕ) (g : ℕ → ℕ → Gp),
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
  have htwo_pos : ∀ n : ℕ, 0 < 2 ^ n := fun n => by
    induction n with
    | zero => omega
    | succ n ih => rw [pow_succ]; omega
  have hfold : ∀ (m k : ℕ) (f r rR : ℕ → F) (G : ℕ → Gp) (H : Gp),
      let L := fun j => eqPoly k (boolBit j) rR
      let C := fun j => pedCom smul (2 ^ m) G H (fun i => f (i + 2 ^ m * j)) (r j)
      let v := fun i => ∑ j ∈ Finset.range (2 ^ k), L j * f (i + 2 ^ m * j)
      let r_fold := ∑ j ∈ Finset.range (2 ^ k), L j * r j
      (∑ j ∈ Finset.range (2 ^ k), smul (L j) (C j)) = pedCom smul (2 ^ m) G H v r_fold := by
    intro m k f r rR G H L C v r_fold
    dsimp only [C, pedCom]
    have hrew : (∑ j ∈ Finset.range (2 ^ k),
        smul (L j) ((∑ i ∈ Finset.range (2 ^ m), smul (f (i + 2 ^ m * j)) (G i)) + smul (r j) H)) =
        (∑ j ∈ Finset.range (2 ^ k), ∑ i ∈ Finset.range (2 ^ m), smul (L j * f (i + 2 ^ m * j)) (G i)) +
        (∑ j ∈ Finset.range (2 ^ k), smul (L j * r j) H) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [haddR, hsumR, ← hmul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hmul]
    rw [hrew, hsum_commG, hsumL]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumL]
  have hmle : ∀ (m k : ℕ) (f rL rR : ℕ → F),
      let v := fun i => ∑ j ∈ Finset.range (2 ^ k), eqPoly k (boolBit j) rR * f (i + 2 ^ m * j)
      (∑ i ∈ Finset.range (2 ^ m), v i * eqPoly m (boolBit i) rL) =
        mleEval (m + k) f (concatPt m rL rR) := by
    intro m k f rL rR v
    unfold mleEval
    rw [pow_add, hsum_split (2 ^ m) (2 ^ k), hsum_commF]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < 2 ^ m := Finset.mem_range.mp hi
    dsimp only [v]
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
          have hd : (i + 2 ^ m * j) / 2 ^ b = i / 2 ^ b + 2 ^ (m - b) * j := by
            rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (htwo_pos b)]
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
        have hc : concatPt m rL rR (m + b) = rR b := by unfold concatPt; simp [hnb]
        have hbit : boolBit (F := F) (i + 2 ^ m * j) (m + b) = boolBit j b := by
          unfold boolBit
          have hd : (i + 2 ^ m * j) / 2 ^ (m + b) = j / 2 ^ b := by
            rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (htwo_pos m),
                Nat.div_eq_of_lt him, zero_add]
          rw [hd]
        rw [hc, hbit]
    rw [heq_split]; ring
  have hcomp : ∀ (M : ℕ) (c r_fold s r_d s_d : F) (v R d : ℕ → F) (G : ℕ → Gp) (G0 H : Gp),
      let C_fold := pedCom smul M G H v r_fold
      let C_y := smul (∑ i ∈ Finset.range M, v i * R i) G0 + smul s H
      let A := pedCom smul M G H d r_d
      let B := smul (∑ i ∈ Finset.range M, d i * R i) G0 + smul s_d H
      let z := fun i => c * v i + d i
      let z_r := c * r_fold + r_d
      let z_s := c * s + s_d
      pedCom smul M G H z z_r = smul c C_fold + A ∧
      smul (∑ i ∈ Finset.range M, z i * R i) G0 + smul z_s H = smul c C_y + B := by
    intro M c r_fold s r_d s_d v R d G G0 H C_fold C_y A B z z_r z_s
    constructor
    · dsimp only [pedCom, C_fold, A, z, z_r]
      rw [haddR, hsumR, haddL, ← hmul]
      have hsum_z : (∑ i ∈ Finset.range M, smul (c * v i + d i) (G i)) =
          (∑ i ∈ Finset.range M, smul c (smul (v i) (G i))) +
          (∑ i ∈ Finset.range M, smul (d i) (G i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [haddL, hmul]
      rw [hsum_z]; abel
    · dsimp only [C_y, B, z, z_s]
      have hdot : (∑ i ∈ Finset.range M, (c * v i + d i) * R i) =
          c * (∑ i ∈ Finset.range M, v i * R i) + (∑ i ∈ Finset.range M, d i * R i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdot, haddL, haddL, haddR, ← hmul, ← hmul]; abel
  have hsound : ∀ (M : ℕ) (c1 c2 cinv zr1 zr2 zs1 zs2 : F) (R z1 z2 : ℕ → F) (G : ℕ → Gp) (G0 H C_fold C_y A B : Gp),
      (c1 - c2) * cinv = 1 →
      pedCom smul M G H z1 zr1 = smul c1 C_fold + A →
      pedCom smul M G H z2 zr2 = smul c2 C_fold + A →
      smul (∑ i ∈ Finset.range M, z1 i * R i) G0 + smul zs1 H = smul c1 C_y + B →
      smul (∑ i ∈ Finset.range M, z2 i * R i) G0 + smul zs2 H = smul c2 C_y + B →
      let v_ext := fun i => (z1 i - z2 i) * cinv
      let r_ext := (zr1 - zr2) * cinv
      let s_ext := (zs1 - zs2) * cinv
      C_fold = pedCom smul M G H v_ext r_ext ∧
      C_y = smul (∑ i ∈ Finset.range M, v_ext i * R i) G0 + smul s_ext H := by
    intro M c1 c2 cinv zr1 zr2 zs1 zs2 R z1 z2 G G0 H C_fold C_y A B hinv hp1 hp2 hy1 hy2 v_ext r_ext s_ext
    have hL : cinv * (c1 - c2) = 1 := by rw [mul_comm]; exact hinv
    constructor
    · have hdiff : smul (c1 - c2) C_fold = pedCom smul M G H (fun i => z1 i - z2 i) (zr1 - zr2) := by
        rw [← hsubL]
        calc smul c1 C_fold - smul c2 C_fold
            = (smul c1 C_fold + A) - (smul c2 C_fold + A) := by abel
          _ = pedCom smul M G H z1 zr1 - pedCom smul M G H z2 zr2 := by rw [hp1, hp2]
          _ = ((∑ i ∈ Finset.range M, smul (z1 i) (G i)) - (∑ i ∈ Finset.range M, smul (z2 i) (G i))) +
              (smul zr1 H - smul zr2 H) := by unfold pedCom; abel
          _ = pedCom smul M G H (fun i => z1 i - z2 i) (zr1 - zr2) := by
              unfold pedCom
              rw [hsubL, ← Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun i _ => hsubL (z1 i) (z2 i) (G i)
      have hm := congrArg (smul cinv) hdiff
      rw [← hmul, hL, h1] at hm
      rw [hm]
      unfold pedCom
      rw [haddR, hsumR, ← hmul]
      have hr : cinv * (zr1 - zr2) = r_ext := by dsimp only [r_ext]; ring
      rw [hr]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hmul]
      congr 1; dsimp only [v_ext]; ring
    · have hdiff : smul (c1 - c2) C_y =
          smul (∑ i ∈ Finset.range M, (z1 i - z2 i) * R i) G0 + smul (zs1 - zs2) H := by
        rw [← hsubL]
        calc smul c1 C_y - smul c2 C_y
            = (smul c1 C_y + B) - (smul c2 C_y + B) := by abel
          _ = (smul (∑ i ∈ Finset.range M, z1 i * R i) G0 + smul zs1 H) -
              (smul (∑ i ∈ Finset.range M, z2 i * R i) G0 + smul zs2 H) := by rw [hy1, hy2]
          _ = (smul (∑ i ∈ Finset.range M, z1 i * R i) G0 - smul (∑ i ∈ Finset.range M, z2 i * R i) G0) +
              (smul zs1 H - smul zs2 H) := by abel
          _ = smul (∑ i ∈ Finset.range M, (z1 i - z2 i) * R i) G0 + smul (zs1 - zs2) H := by
              rw [hsubL, hsubL, ← Finset.sum_sub_distrib]
              congr 2
              refine Finset.sum_congr rfl fun i _ => by ring
      have hm := congrArg (smul cinv) hdiff
      rw [← hmul, hL, h1, haddR, ← hmul, ← hmul] at hm
      rw [hm]
      have hs : cinv * (zs1 - zs2) = s_ext := by dsimp only [s_ext]; ring
      rw [hs]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [v_ext]; ring
  exact ⟨hfold, hmle, hcomp, hsound⟩

end B82G_2
