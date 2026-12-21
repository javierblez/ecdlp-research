import Mathlib

/-!
# Pippenger (1976) Bucket Multi-Scalar Multiplication (MSM), Signed-Digit Half-Buckets,
# Straus-Shamir Simultaneous Multi-Exponentiation, and j = 0 GLV-Split MSM

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Base-`W` Window Decomposition**: exact representation `∑ j, ((s / W^j) % W) * W^j = s`
   for every `s < W^m`.
2. **Pippenger Single-Window Bucket Aggregation**: exact identity
   `∑ i, d_i • P_i = ∑ b, b • bucketSum(b)`.
3. **Pippenger Running-Sum Triangle Reduction (Zero Scalar Multiplications per Window)**:
   exact proof that `∑_{k=1}^{M} (∑_{j=k}^{M} B_j) = ∑_{b=1}^{M} b • B_b`, plus exact
   two-accumulator iterative recurrence `pippengerTriangleIter` requiring only `2 * M` additions.
4. **Full Multi-Window Horner Pippenger MSM**: exact end-to-end correctness of the complete
   windowed bucket + running-sum triangle + Horner accumulation algorithm equal to `∑ i, s_i • P_i`.
5. **Signed-Digit Half-Bucket Optimization**: exact identity folding `±b` buckets into `1..H`,
   halving bucket memory and triangle-sum additions.
6. **Straus-Shamir (1964) Simultaneous Multi-Scalar Multiplication**: exact bit-by-bit doubling
   plus subset-sum recurrence equal to `∑ i, s_i • P_i`.
7. **`j = 0` GLV Endomorphism 2-Split MSM**: exact decomposition of an `n`-point MSM under a
   group endomorphism `φ(P) = λ • P` into a `2n`-point half-bit-length MSM.
-/

namespace PippengerMSM

open scoped BigOperators

/-! ## Section 1: Exact Base-W Window Decomposition -/

/-- Exact `m`-window base-`W` decomposition of any scalar `s < W^m`. -/
theorem baseW_decomp_exact (W : ℕ) (hW : 1 ≤ W) :
    ∀ (m s : ℕ), s < W ^ m →
      ∑ j : Fin m, ((s / W ^ j.val) % W) * W ^ j.val = s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    simp only [pow_zero] at hs
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ m ih =>
    intro s hs
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hdiv : s / W < W ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < W)]
      simpa [pow_succ', mul_comm] using hs
    have hshift :
        ∑ i : Fin m, (s / W ^ (i.val + 1) % W) * W ^ (i.val + 1) =
        W * ∑ i : Fin m, ((s / W) / W ^ i.val % W) * W ^ i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hpow : W ^ (i.val + 1) = W * W ^ i.val := by rw [pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ih (s / W) hdiv]
    have hdm := Nat.div_add_mod s W
    omega

/-! ## Section 2: Pippenger Single-Window Bucket Aggregation -/

/-- Pippenger bucket `b`: sum of all points `P i` whose window digit `d i` equals `b`. -/
def bucketSum {G : Type*} [AddCommGroup G] {n : ℕ} (W : ℕ)
    (P : Fin n → G) (d : Fin n → ℕ) (b : Fin W) : G :=
  ∑ i : Fin n, if d i = b.val then P i else 0

/-- **Pippenger Single-Window Bucket Identity**:
    grouping points by their window digit `d i < W` exactly computes `∑ i, (d i) • P i`. -/
theorem pippenger_window_exact {G : Type*} [AddCommGroup G] {n W : ℕ}
    (P : Fin n → G) (d : Fin n → ℕ) (hd : ∀ i : Fin n, d i < W) :
    ∑ i : Fin n, (d i) • P i = ∑ b : Fin W, b.val • bucketSum W P d b := by
  unfold bucketSum
  trans (∑ b : Fin W, ∑ i : Fin n, b.val • (if d i = b.val then P i else 0))
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hterm : ∀ b : Fin W, b.val • (if d i = b.val then P i else 0) =
        if b = ⟨d i, hd i⟩ then (d i) • P i else 0 := by
      intro b
      by_cases h : b = ⟨d i, hd i⟩
      · subst h
        simp
      · have hval : d i ≠ b.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hval]
    simp_rw [hterm]
    simp
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.smul_sum]

/-- Bucket 0 contributes `0 • B_0 = 0`, so the bucket sum restricts to `b ∈ {1, ..., W - 1}`. -/
theorem pippenger_drop_zero_bucket {G : Type*} [AddCommGroup G] {W : ℕ} (hW : 1 ≤ W)
    (B : ℕ → G) :
    (∑ b : Fin W, b.val • B b.val) = ∑ b ∈ Finset.Icc 1 (W - 1), b • B b := by
  have h1 : (∑ b : Fin W, b.val • B b.val) = ∑ b ∈ Finset.range W, b • B b := by
    rw [Fin.sum_univ_eq_sum_range (fun b => b • B b) W]
  rw [h1]
  cases W with
  | zero => omega
  | succ M =>
    simp only [Nat.add_sub_cancel]
    have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0nm : 0 ∉ Finset.Icc 1 M := by simp
    rw [hset, Finset.sum_insert h0nm, zero_smul, zero_add]

/-! ## Section 3: Pippenger Running-Sum Triangle Reduction (Zero Scalar Muls) -/

/-- Suffix running sum `R(M, k) = ∑_{j=k}^{M} B_j`. -/
def runningSum {G : Type*} [AddCommGroup G] (B : ℕ → G) (M k : ℕ) : G :=
  ∑ j ∈ Finset.Icc k M, B j

/-- Triangle sum `T(M) = ∑_{k=1}^{M} R(M, k)`. -/
def triangleSum {G : Type*} [AddCommGroup G] (B : ℕ → G) (M : ℕ) : G :=
  ∑ k ∈ Finset.Icc 1 M, runningSum B M k

/-- **Pippenger Running-Sum Triangle Identity**:
    `∑_{k=1}^{M} (∑_{j=k}^{M} B_j) = ∑_{b=1}^{M} b • B_b`, eliminating ALL scalar
    multiplications inside a Pippenger window. -/
theorem pippenger_triangle_running_sum_exact {G : Type*} [AddCommGroup G]
    (B : ℕ → G) :
    ∀ M : ℕ, triangleSum B M = ∑ b ∈ Finset.Icc 1 M, b • B b := by
  intro M
  induction M with
  | zero =>
    unfold triangleSum
    simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : M + 1 ∉ Finset.Icc 1 M := by
      simp only [Finset.mem_Icc]
      omega
    have hstep : ∀ k ∈ Finset.Icc 1 M,
        runningSum B (M + 1) k = runningSum B M k + B (M + 1) := by
      intro k hk
      unfold runningSum
      have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hIcck : Finset.Icc k (M + 1) = insert (M + 1) (Finset.Icc k M) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnm : M + 1 ∉ Finset.Icc k M := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcck, Finset.sum_insert hnm, add_comm]
    unfold triangleSum
    rw [hIcc, Finset.sum_insert hnotmem]
    have htop : runningSum B (M + 1) (M + 1) = B (M + 1) := by
      unfold runningSum
      simp
    rw [htop]
    have hsum : ∑ k ∈ Finset.Icc 1 M, runningSum B (M + 1) k =
        (∑ k ∈ Finset.Icc 1 M, runningSum B M k) + M • B (M + 1) := by
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const]
      simp [Nat.card_Icc]
    rw [hsum]
    change B (M + 1) + (triangleSum B M + M • B (M + 1)) =
      ∑ b ∈ insert (M + 1) (Finset.Icc 1 M), b • B b
    rw [ih, Finset.sum_insert hnotmem, succ_nsmul']
    abel

/-- Concrete top-down two-accumulator Pippenger bucket-reduction loop:
    processes buckets `M, M-1, ..., 1` using exactly `2` additions per step
    (`r' = r + B(k)`, `t' = t + r'`). -/
def pippengerTriangleLoop {G : Type*} [AddCommGroup G] (B : ℕ → G) : ℕ → G × G
  | 0 => (0, 0)
  | k + 1 =>
    let st := pippengerTriangleLoop (fun j => B (j + 1)) k
    let r' := st.1 + B 1
    let t' := st.2 + r'
    (r', t')

/-- Exact loop invariant for the `2 * M`-addition two-accumulator Pippenger triangle loop. -/
theorem pippenger_triangle_loop_exact {G : Type*} [AddCommGroup G] :
    ∀ (M : ℕ) (B : ℕ → G),
      (pippengerTriangleLoop B M).1 = ∑ j ∈ Finset.Icc 1 M, B j ∧
      (pippengerTriangleLoop B M).2 = ∑ b ∈ Finset.Icc 1 M, b • B b := by
  intro M
  induction M with
  | zero =>
    intro B
    simp [pippengerTriangleLoop]
  | succ M ih =>
    intro B
    rcases ih (fun j => B (j + 1)) with ⟨hr, ht⟩
    unfold pippengerTriangleLoop
    dsimp only
    rw [hr, ht]
    have hshift1 : (∑ j ∈ Finset.Icc 1 M, B (j + 1)) = ∑ j ∈ Finset.Icc 2 (M + 1), B j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ hab; omega
      · intro b hb; refine ⟨b - 1, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at hb ⊢; omega
        · simp only [Finset.mem_Icc] at hb; omega
      · intro _ _; rfl
    have hshift2 : (∑ j ∈ Finset.Icc 1 M, j • B (j + 1)) =
        ∑ j ∈ Finset.Icc 2 (M + 1), (j - 1) • B j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ hab; omega
      · intro b hb; refine ⟨b - 1, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at hb ⊢; omega
        · simp only [Finset.mem_Icc] at hb; omega
      · intro j _; simp
    have hsplit : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm1 : 1 ∉ Finset.Icc 2 (M + 1) := by simp
    have hr' : (∑ j ∈ Finset.Icc 1 M, B (j + 1)) + B 1 = ∑ j ∈ Finset.Icc 1 (M + 1), B j := by
      rw [hshift1, hsplit, Finset.sum_insert hnm1, add_comm]
    refine ⟨hr', ?_⟩
    rw [hr', hshift2, hsplit, Finset.sum_insert hnm1, Finset.sum_insert hnm1, one_smul]
    have hcombine :
        (∑ j ∈ Finset.Icc 2 (M + 1), (j - 1) • B j) +
        (∑ j ∈ Finset.Icc 2 (M + 1), B j) =
        ∑ j ∈ Finset.Icc 2 (M + 1), j • B j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj2 : 1 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
      have hsub : (j - 1) + 1 = j := Nat.sub_add_cancel hj2
      calc (j - 1) • B j + B j
          = (j - 1) • B j + 1 • B j := by rw [one_smul]
        _ = ((j - 1) + 1) • B j := by rw [← add_nsmul]
        _ = j • B j := by rw [hsub]
    calc (∑ j ∈ Finset.Icc 2 (M + 1), (j - 1) • B j) + (B 1 + ∑ j ∈ Finset.Icc 2 (M + 1), B j)
        = B 1 + ((∑ j ∈ Finset.Icc 2 (M + 1), (j - 1) • B j) + ∑ j ∈ Finset.Icc 2 (M + 1), B j) := by
            abel
      _ = B 1 + ∑ j ∈ Finset.Icc 2 (M + 1), j • B j := by rw [hcombine]

/-! ## Section 4: Full Multi-Window Horner Pippenger MSM Exactness -/

/-- Recursive Horner evaluation of `m` base-`W` window totals `f 0, ..., f (m - 1)`. -/
def hornerMSM {G : Type*} [AddCommGroup G] (W : ℕ) (f : ℕ → G) : ℕ → G
  | 0 => 0
  | k + 1 => f 0 + W • hornerMSM W (fun j => f (j + 1)) k

/-- Horner evaluation exactly equals `∑ j : Fin m, (W ^ j) • f j`. -/
theorem hornerMSM_eq_sum {G : Type*} [AddCommGroup G] (W : ℕ) :
    ∀ (m : ℕ) (f : ℕ → G),
      hornerMSM W f m = ∑ j : Fin m, (W ^ j.val) • f j.val := by
  intro m
  induction m with
  | zero =>
    intro f
    simp [hornerMSM]
  | succ m ih =>
    intro f
    unfold hornerMSM
    rw [ih (fun j => f (j + 1)), Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_nsmul, pow_succ]

/-- Full Pippenger window bucket function (indexed by `ℕ` for triangle reduction). -/
def windowBucketNat {G : Type*} [AddCommGroup G] {n : ℕ}
    (W : ℕ) (P : Fin n → G) (s : Fin n → ℕ) (j b : ℕ) : G :=
  ∑ i : Fin n, if (s i / W ^ j) % W = b then P i else 0

/-- **Complete End-to-End Pippenger MSM Algorithm Exactness**:
    combining base-`W` windowing, per-window bucket aggregation, the zero-multiplication
    two-accumulator running-sum triangle loop, and Horner window accumulation computes the
    exact multi-scalar product `∑ i : Fin n, (s i) • P i`. -/
theorem pippenger_full_msm_exact {G : Type*} [AddCommGroup G] {n m W : ℕ}
    (hW : 1 ≤ W) (P : Fin n → G) (s : Fin n → ℕ) (hs : ∀ i : Fin n, s i < W ^ m) :
    hornerMSM W (fun j => (pippengerTriangleLoop (windowBucketNat W P s j) (W - 1)).2) m =
      ∑ i : Fin n, (s i) • P i := by
  rw [hornerMSM_eq_sum]
  have hwin : ∀ j : Fin m,
      (pippengerTriangleLoop (windowBucketNat W P s j.val) (W - 1)).2 =
      ∑ i : Fin n, ((s i / W ^ j.val) % W) • P i := by
    intro j
    rw [(pippenger_triangle_loop_exact (W - 1) (windowBucketNat W P s j.val)).2]
    rw [← pippenger_drop_zero_bucket hW (windowBucketNat W P s j.val)]
    have hmod : ∀ i : Fin n, (s i / W ^ j.val) % W < W :=
      fun i => Nat.mod_lt _ (by omega)
    rw [pippenger_window_exact P (fun i => (s i / W ^ j.val) % W) hmod]
    rfl
  simp_rw [hwin, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hterm : ∀ j : Fin m,
      (W ^ j.val) • (((s i / W ^ j.val) % W) • P i) =
      (((s i / W ^ j.val) % W) * W ^ j.val) • P i := by
    intro j
    rw [← mul_nsmul, mul_comm]
  have hsum_nsmul : ∀ (sFin : Finset (Fin m)) (c : Fin m → ℕ) (x : G),
      (∑ j ∈ sFin, c j • x) = (∑ j ∈ sFin, c j) • x := by
    intro sFin c x
    induction sFin using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, ih, add_nsmul]
  simp_rw [hterm]
  rw [hsum_nsmul, baseW_decomp_exact W hW m (s i) (hs i)]

/-! ## Section 5: Signed-Digit Half-Bucket Optimization -/

/-- Signed bucket `b ∈ {1, ..., H}`: adds `+P i` when `sd i = +b` and `-P i` when `sd i = -b`,
    halving the number of buckets and triangle additions compared to unsigned buckets. -/
def signedBucketSum {G : Type*} [AddCommGroup G] {n : ℕ}
    (P : Fin n → G) (sd : Fin n → ℤ) (b : ℕ) : G :=
  ∑ i : Fin n, if sd i = (b : ℤ) then P i else if sd i = -(b : ℤ) then -P i else 0

/-- **Signed-Digit Half-Bucket Exactness**:
    folding `+b` and `-b` digits into `H` signed buckets and applying the zero-mul triangle loop
    exactly computes `∑ i, (sd i) • P i` for any signed digits `-H ≤ sd i ≤ H`. -/
theorem pippenger_signed_half_bucket_exact {G : Type*} [AddCommGroup G] {n H : ℕ}
    (P : Fin n → G) (sd : Fin n → ℤ) (hsd : ∀ i : Fin n, -(H : ℤ) ≤ sd i ∧ sd i ≤ (H : ℤ)) :
    (pippengerTriangleLoop (signedBucketSum P sd) H).2 = ∑ i : Fin n, (sd i) • P i := by
  rw [(pippenger_triangle_loop_exact H (signedBucketSum P sd)).2]
  unfold signedBucketSum
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rcases hsd i with ⟨hlo, hhi⟩
  by_cases h0 : sd i = 0
  · rw [h0, zero_zsmul]
    apply Finset.sum_eq_zero
    intro b hb
    have hbpos : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have h1 : (0 : ℤ) ≠ (b : ℤ) := by omega
    have h2 : (0 : ℤ) ≠ -(b : ℤ) := by omega
    simp [h1, h2]
  · by_cases hpos : 0 < sd i
    · set k : ℕ := (sd i).toNat
      have hk_eq : (k : ℤ) = sd i := Int.toNat_of_nonneg (by omega)
      have hk_mem : k ∈ Finset.Icc 1 H := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single k]
      · simp only [hk_eq.symm, ↓reduceIte]
        rw [natCast_zsmul]
      · intro b hb hbk
        have hbpos : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have h1 : sd i ≠ (b : ℤ) := by omega
        have h2 : sd i ≠ -(b : ℤ) := by omega
        simp [h1, h2]
      · intro hnk; exact absurd hk_mem hnk
    · set k : ℕ := (-sd i).toNat
      have hk_eq : (k : ℤ) = -sd i := Int.toNat_of_nonneg (by omega)
      have hk_neg : sd i = -(k : ℤ) := by omega
      have hk_mem : k ∈ Finset.Icc 1 H := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single k]
      · have hne : -(k : ℤ) ≠ (k : ℤ) := by omega
        rw [hk_neg]
        simp only [hne, ↓reduceIte, smul_neg, neg_zsmul, natCast_zsmul]
      · intro b hb hbk
        have hbpos : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have h1 : sd i ≠ (b : ℤ) := by omega
        have h2 : sd i ≠ -(b : ℤ) := by omega
        simp [h1, h2]
      · intro hnk; exact absurd hk_mem hnk

/-! ## Section 6: Straus-Shamir (1964) Simultaneous Multi-Scalar Multiplication -/

/-- Straus-Shamir bit-level simultaneous multi-scalar step:
    processes bit-planes `0, ..., m - 1` using `1` doubling + `1` subset addition per bit-plane. -/
def strausShamir {G : Type*} [AddCommGroup G] {n : ℕ}
    (P : Fin n → G) (s : Fin n → ℕ) : ℕ → G
  | 0 => 0
  | k + 1 =>
    (∑ i : Fin n, if s i % 2 = 1 then P i else 0) +
      2 • strausShamir P (fun i => s i / 2) k

/-- **Straus-Shamir (1964) Simultaneous MSM Exactness**:
    for all `s i < 2^m`, `strausShamir P s m = ∑ i : Fin n, (s i) • P i`. -/
theorem straus_shamir_exact {G : Type*} [AddCommGroup G] {n : ℕ}
    (P : Fin n → G) :
    ∀ (m : ℕ) (s : Fin n → ℕ), (∀ i : Fin n, s i < 2 ^ m) →
      strausShamir P s m = ∑ i : Fin n, (s i) • P i := by
  intro m
  induction m with
  | zero =>
    intro s hs
    unfold strausShamir
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : s i = 0 := by have := hs i; simp at this; omega
    simp [hi]
  | succ m ih =>
    intro s hs
    unfold strausShamir
    have hhalf : ∀ i : Fin n, s i / 2 < 2 ^ m := by
      intro i
      have := hs i
      rw [pow_succ'] at this
      omega
    rw [ih (fun i => s i / 2) hhalf, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hbit : (if s i % 2 = 1 then P i else 0) = (s i % 2) • P i := by
      by_cases h1 : s i % 2 = 1
      · simp [h1]
      · have h0 : s i % 2 = 0 := by omega
        simp [h0]
    rw [hbit, ← mul_nsmul, ← add_nsmul]
    have hdm : s i % 2 + s i / 2 * 2 = s i := by omega
    rw [hdm]

/-! ## Section 7: j = 0 GLV Endomorphism 2-Split MSM & Cost Accounting -/

/-- **j = 0 GLV Endomorphism 2-Split MSM Identity**:
    if `φ : G →+ G` is an efficient `j = 0` CM endomorphism with `∀ i, φ (P i) = lam • P i`,
    then decomposing `k_i = k0_i + lam * k1_i` exactly splits an `n`-point MSM into a `2n`-point
    half-bit-length MSM `(∑ k0_i • P_i) + (∑ k1_i • φ(P_i))`. -/
theorem glv_j0_msm_two_split {G : Type*} [AddCommGroup G] {n : ℕ}
    (φ : G →+ G) (lam : ℤ) (P : Fin n → G) (hφ : ∀ i : Fin n, φ (P i) = lam • P i)
    (k0 k1 : Fin n → ℤ) :
    ∑ i : Fin n, (k0 i + lam * k1 i) • P i =
      (∑ i : Fin n, (k0 i) • P i) + (∑ i : Fin n, (k1 i) • φ (P i)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hφ i, add_zsmul, mul_comm lam (k1 i), mul_zsmul]

/-- Pippenger exact per-window + Horner group-addition cost model:
    for `numWin` windows of width `c ≥ 1`, `n` points, and signed half-buckets (`2^(c-1)` buckets):
    bucket accumulation takes `≤ n`, triangle reduction takes `2 * 2^(c-1) = 2^c`,
    and Horner doubling takes `c` doublings per window. -/
def pippengerSignedWindowOps (n numWin c : ℕ) : ℕ :=
  numWin * (n + 2 ^ c + c)

/-- Unsigned Pippenger window ops (`2^c` buckets -> `2 * 2^c` triangle additions). -/
def pippengerUnsignedWindowOps (n numWin c : ℕ) : ℕ :=
  numWin * (n + 2 * 2 ^ c + c)

/-- Signed half-bucket Pippenger strictly saves `numWin * 2^c` group additions over unsigned Pippenger. -/
theorem pippenger_signed_savings_exact (n numWin c : ℕ) :
    pippengerUnsignedWindowOps n numWin c =
      pippengerSignedWindowOps n numWin c + numWin * 2 ^ c := by
  unfold pippengerUnsignedWindowOps pippengerSignedWindowOps
  ring

/-- GLV 2-split (`2n` points, `numWin` half-length windows vs `n` points, `2 * numWin` full-length
    windows) saves `numWin * (2^c + c)` bucket/Horner group operations at identical window width `c`. -/
theorem glv_two_split_bucket_horner_savings (n numWin c : ℕ) :
    pippengerSignedWindowOps n (2 * numWin) c =
      pippengerSignedWindowOps (2 * n) numWin c + numWin * (2 ^ c + c) := by
  unfold pippengerSignedWindowOps
  ring

end PippengerMSM
