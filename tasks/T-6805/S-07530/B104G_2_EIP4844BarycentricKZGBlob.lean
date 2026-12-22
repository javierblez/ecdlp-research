import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B104G_2

def evalPoly {F : Type*} [CommRing F] (N : ℕ) (c : ℕ → F) (x : F) : F :=
  ∑ j ∈ Finset.range N, c j * x ^ j

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- Ethereum `EIP-4844` Danksharding Roots-of-Unity Barycentric Evaluation &
    Lagrange-Basis Evaluation-Form `KZG` Blob Opening Completeness Theorem. -/
theorem eip4844_barycentric_kzg_blob
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (N : ℕ) (ω ω_inv N_inv : F)
    (hω_inv : ω * ω_inv = 1)
    (hωN : ω ^ N = 1)
    (hN_inv : N_inv * (N : F) = 1)
    (hroot : ∀ j < N, ∀ t < N, j ≠ t → ∑ k ∈ Finset.range N, (ω ^ j * ω_inv ^ t) ^ k = 0) :
    (∀ (c d : ℕ → F) (z : F),
      (∀ k < N, d k * (z - ω ^ k) = 1) →
      let y := fun k => evalPoly N c (ω ^ k)
      (z ^ N - 1) * (∑ k ∈ Finset.range N, y k * ω ^ k * d k) = (N : F) * evalPoly N c z ∧
      evalPoly N c z = N_inv * (z ^ N - 1) * (∑ k ∈ Finset.range N, y k * ω ^ k * d k)) ∧
    (∀ (c d l : ℕ → F) (z zn_inv τ : F) (G : Gp),
      0 < N →
      zn_inv * (z ^ N - 1) = 1 →
      (∀ k < N, d k * (z - ω ^ k) = 1) →
      (∀ k < N, (τ - ω ^ k) * l k = N_inv * (τ ^ N - 1) * ω ^ k) →
      (∑ k ∈ Finset.range N, l k) = 1 →
      let y := fun k => evalPoly N c (ω ^ k)
      let v := evalPoly N c z
      let L := fun k => smul (l k) G
      let C := ∑ k ∈ Finset.range N, smul (y k) (L k)
      let Q := ∑ k ∈ Finset.range N, smul ((v - y k) * d k) (L k)
      smul (τ - z) Q = C - smul v G) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ a : F, smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (f i) P) = smul (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (a : F) (M : ℕ) (g : ℕ → Gp),
      smul a (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, smul a (g i) := by
    intro a M g
    induction M with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hgeom : ∀ (x : F) (m : ℕ), (x - 1) * (∑ t ∈ Finset.range m, x ^ t) = x ^ m - 1 := by
    intro x m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hω_inv_N : ω_inv ^ N = 1 := by
    have h1 : (ω * ω_inv) ^ N = 1 := by rw [hω_inv, one_pow]
    rw [mul_pow, hωN, one_mul] at h1
    exact h1
  have hbary_kernel : ∀ (d : ℕ → F) (z : F) (k : ℕ), k < N →
      (∀ i < N, d i * (z - ω ^ i) = 1) →
      (z ^ N - 1) * (ω ^ k * d k) = ∑ t ∈ Finset.range N, z ^ t * (ω_inv ^ k) ^ t := by
    intro d z k hk hd
    have hwk_inv : ω ^ k * ω_inv ^ k = 1 := by rw [← mul_pow, hω_inv, one_pow]
    have hwk_inv_N : (ω_inv ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω_inv_N, one_pow]
    have hstep : (z - ω ^ k) * (∑ t ∈ Finset.range N, z ^ t * (ω_inv ^ k) ^ t) =
        ω ^ k * (z ^ N - 1) := by
      have hsub : (z - ω ^ k) = ω ^ k * (z * ω_inv ^ k - 1) := by
        symm
        calc ω ^ k * (z * ω_inv ^ k - 1)
            = z * (ω ^ k * ω_inv ^ k) - ω ^ k := by ring
          _ = z - ω ^ k := by rw [hwk_inv, mul_one]
      have hpow_eq : (∑ t ∈ Finset.range N, z ^ t * (ω_inv ^ k) ^ t) =
          ∑ t ∈ Finset.range N, (z * ω_inv ^ k) ^ t :=
        Finset.sum_congr rfl fun t _ => (mul_pow z (ω_inv ^ k) t).symm
      rw [hsub, hpow_eq, mul_assoc, hgeom, mul_pow, hwk_inv_N, mul_one]
    calc (z ^ N - 1) * (ω ^ k * d k)
        = d k * (ω ^ k * (z ^ N - 1)) := by ring
      _ = d k * ((z - ω ^ k) * (∑ t ∈ Finset.range N, z ^ t * (ω_inv ^ k) ^ t)) := by rw [← hstep]
      _ = (d k * (z - ω ^ k)) * (∑ t ∈ Finset.range N, z ^ t * (ω_inv ^ k) ^ t) := by ring
      _ = ∑ t ∈ Finset.range N, z ^ t * (ω_inv ^ k) ^ t := by rw [hd k hk, one_mul]
  have hbary : ∀ (c d : ℕ → F) (z : F),
      (∀ k < N, d k * (z - ω ^ k) = 1) →
      (z ^ N - 1) * (∑ k ∈ Finset.range N, evalPoly N c (ω ^ k) * ω ^ k * d k) =
        (N : F) * evalPoly N c z := by
    intro c d z hd
    rw [Finset.mul_sum]
    have hexp : (∑ k ∈ Finset.range N, (z ^ N - 1) * (evalPoly N c (ω ^ k) * ω ^ k * d k)) =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ t ∈ Finset.range N,
          c j * z ^ t * (ω ^ j * ω_inv ^ t) ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < N := Finset.mem_range.mp hk
      calc (z ^ N - 1) * (evalPoly N c (ω ^ k) * ω ^ k * d k)
          = evalPoly N c (ω ^ k) * ((z ^ N - 1) * (ω ^ k * d k)) := by ring
        _ = (∑ j ∈ Finset.range N, c j * (ω ^ k) ^ j) *
            (∑ t ∈ Finset.range N, z ^ t * (ω_inv ^ k) ^ t) := by
              rw [hbary_kernel d z k hk_lt hd]; rfl
        _ = ∑ j ∈ Finset.range N, ∑ t ∈ Finset.range N,
              c j * z ^ t * (ω ^ j * ω_inv ^ t) ^ k := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k j, mul_comm k t]
              ring
    rw [hexp, sum_range_comm]
    have hswap2 : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ t ∈ Finset.range N,
        c j * z ^ t * (ω ^ j * ω_inv ^ t) ^ k) =
        ∑ j ∈ Finset.range N, ∑ t ∈ Finset.range N,
          c j * z ^ t * (∑ k ∈ Finset.range N, (ω ^ j * ω_inv ^ t) ^ k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum_range_comm]
      refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [hswap2]
    dsimp only [evalPoly]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < N := Finset.mem_range.mp hj
    rw [← Finset.add_sum_erase (Finset.range N) _ hj]
    have hdiag : (∑ k ∈ Finset.range N, (ω ^ j * ω_inv ^ j) ^ k) = (N : F) := by
      have h1 : ω ^ j * ω_inv ^ j = 1 := by rw [← mul_pow, hω_inv, one_pow]
      simp [h1]
    have hoff : (∑ t ∈ (Finset.range N).erase j,
        c j * z ^ t * ∑ k ∈ Finset.range N, (ω ^ j * ω_inv ^ t) ^ k) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hmem := Finset.mem_erase.mp ht
      rw [hroot j hj_lt t (Finset.mem_range.mp hmem.2) hmem.1.symm, mul_zero]
    rw [hdiag, hoff, add_zero]; ring
  constructor
  · intro c d z hd y
    have h1 := hbary c d z hd
    refine ⟨h1, ?_⟩
    calc evalPoly N c z = 1 * evalPoly N c z := (one_mul _).symm
      _ = (N_inv * (N : F)) * evalPoly N c z := by rw [hN_inv]
      _ = N_inv * ((N : F) * evalPoly N c z) := by ring
      _ = N_inv * ((z ^ N - 1) * ∑ k ∈ Finset.range N, y k * ω ^ k * d k) := by rw [← h1]
      _ = N_inv * (z ^ N - 1) * ∑ k ∈ Finset.range N, y k * ω ^ k * d k := by ring
  · intro c d l z zn_inv τ G hNpos hzn hd hl hsuml y v L C Q
    dsimp only [Q, C, L]
    rw [hsumR]
    have hLHS : (∑ k ∈ Finset.range N, smul (τ - z) (smul ((v - y k) * d k) (smul (l k) G))) =
        smul (∑ k ∈ Finset.range N, (τ - z) * ((v - y k) * d k) * l k) G := by
      rw [← hsumL]
      refine Finset.sum_congr rfl fun k _ => by rw [← hmul, ← hmul]
    have hRHS : (∑ k ∈ Finset.range N, smul (y k) (smul (l k) G)) - smul v G =
        smul (∑ k ∈ Finset.range N, (y k - v) * l k) G := by
      have hC : (∑ k ∈ Finset.range N, smul (y k) (smul (l k) G)) =
          smul (∑ k ∈ Finset.range N, y k * l k) G := by
        rw [← hsumL]; exact Finset.sum_congr rfl fun k _ => (hmul _ _ _).symm
      have hv : smul v G = smul (∑ k ∈ Finset.range N, v * l k) G := by
        rw [← Finset.mul_sum, hsuml, mul_one]
      rw [hC, hv, ← hsubL, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hLHS, hRHS]
    congr 1
    have hsplit : ∀ k < N, (τ - z) * ((v - y k) * d k) * l k =
        (y k - v) * l k - N_inv * (τ ^ N - 1) * ((y k - v) * ω ^ k * d k) := fun k hk => by
      calc (τ - z) * ((v - y k) * d k) * l k
          = (y k - v) * (d k * (z - ω ^ k)) * l k - (y k - v) * d k * ((τ - ω ^ k) * l k) := by ring
        _ = (y k - v) * 1 * l k - (y k - v) * d k * (N_inv * (τ ^ N - 1) * ω ^ k) := by
              rw [hd k hk, hl k hk]
        _ = (y k - v) * l k - N_inv * (τ ^ N - 1) * ((y k - v) * ω ^ k * d k) := by ring
    have hconst_eval : ∀ x : F, evalPoly N (fun j => if j = 0 then v else 0) x = v := fun x => by
      dsimp only [evalPoly]
      have hite : (∑ j ∈ Finset.range N, (if j = 0 then v else 0) * x ^ j) =
          ∑ j ∈ Finset.range N, if j = 0 then v * x ^ j else 0 :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hite, Finset.sum_ite_eq' (Finset.range N) 0, if_pos (Finset.mem_range.mpr hNpos), pow_zero, mul_one]
    have hconst_bary : (z ^ N - 1) * (∑ k ∈ Finset.range N, v * ω ^ k * d k) = (N : F) * v := by
      have h := hbary (fun j => if j = 0 then v else 0) d z hd
      simpa only [hconst_eval] using h
    have hzero_sum : (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k) = 0 := by
      have hdiff : (z ^ N - 1) * (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k) = 0 := by
        have hsub : (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k) =
            (∑ k ∈ Finset.range N, y k * ω ^ k * d k) - (∑ k ∈ Finset.range N, v * ω ^ k * d k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsub, mul_sub, hbary c d z hd, hconst_bary, sub_self]
      calc (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k)
          = 1 * (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k) := (one_mul _).symm
        _ = (zn_inv * (z ^ N - 1)) * (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k) := by rw [hzn]
        _ = zn_inv * ((z ^ N - 1) * (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k)) := by ring
        _ = zn_inv * 0 := by rw [hdiff]
        _ = 0 := mul_zero _
    calc (∑ k ∈ Finset.range N, (τ - z) * ((v - y k) * d k) * l k)
        = ∑ k ∈ Finset.range N, ((y k - v) * l k - N_inv * (τ ^ N - 1) * ((y k - v) * ω ^ k * d k)) :=
          Finset.sum_congr rfl fun k hk => hsplit k (Finset.mem_range.mp hk)
      _ = (∑ k ∈ Finset.range N, (y k - v) * l k) -
          N_inv * (τ ^ N - 1) * (∑ k ∈ Finset.range N, (y k - v) * ω ^ k * d k) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ k ∈ Finset.range N, (y k - v) * l k := by rw [hzero_sum, mul_zero, sub_zero]

end B104G_2
