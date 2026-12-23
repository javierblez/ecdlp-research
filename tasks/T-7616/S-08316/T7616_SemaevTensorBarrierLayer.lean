import Mathlib

open scoped BigOperators
open Polynomial

namespace SemaevTensorBarrier

/-! ## Finite tensor / CP-rank / flattening model -/

abbrev Tensor3 (F I J K : Type*) := I → J → K → F
abbrev Tensor5 (F I J K L M : Type*) := I → J → K → L → M → F

def rankOne {F I J K : Type*} [Mul F] (u : I → F) (v : J → F) (w : K → F) :
    Tensor3 F I J K :=
  fun i j k => u i * v j * w k

def cpRankAtMost {F I J K : Type*} [Field F] (r : ℕ) (T : Tensor3 F I J K) : Prop :=
  ∃ u : Fin r → I → F, ∃ v : Fin r → J → F, ∃ w : Fin r → K → F,
    ∀ i j k, T i j k = ∑ s : Fin r, u s i * v s j * w s k

def cpRank5AtMost {F I J K L M : Type*} [Field F] (r : ℕ)
    (T : Tensor5 F I J K L M) : Prop :=
  ∃ u : Fin r → I → F, ∃ v : Fin r → J → F, ∃ w : Fin r → K → F,
    ∃ z : Fin r → L → F, ∃ q : Fin r → M → F,
      ∀ i j k l m, T i j k l m = ∑ s : Fin r, u s i * v s j * w s k * z s l * q s m

def flattenLeft {F I J K : Type*} (T : Tensor3 F I J K) :
    Matrix I (J × K) F :=
  fun i jk => T i jk.1 jk.2

def flattenRight {F I J K : Type*} (T : Tensor3 F I J K) :
    Matrix (I × J) K F :=
  fun ij k => T ij.1 ij.2 k

def flattenPair {F I J K L : Type*} (T : I → J → K → L → F) :
    Matrix (I × J) (K × L) F :=
  fun ij kl => T ij.1 ij.2 kl.1 kl.2

def flattenPairTriple {F I J K L M : Type*} (T : I → J → K → L → M → F) :
    Matrix (I × J) (K × L × M) F :=
  fun ij klm => T ij.1 ij.2 klm.1 klm.2.1 klm.2.2

theorem rank_flattenLeft_le_of_cpRankAtMost {F I J K : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] {r : ℕ} {T : Tensor3 F I J K}
    (hT : cpRankAtMost r T) :
    (flattenLeft T).rank ≤ r := by
  rcases hT with ⟨u, v, w, hT⟩
  let A : Matrix I (Fin r) F := fun i s => u s i
  let B : Matrix (Fin r) (J × K) F := fun s jk => v s jk.1 * w s jk.2
  have hEq : flattenLeft T = A * B := by
    ext i jk
    rw [Matrix.mul_apply]
    simp only [flattenLeft, A, B]
    rw [hT i jk.1 jk.2]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hEq]
  refine (Matrix.rank_mul_le_left A B).trans ?_
  exact (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin r)

theorem rank_flattenRight_le_of_cpRankAtMost {F I J K : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] {r : ℕ} {T : Tensor3 F I J K}
    (hT : cpRankAtMost r T) :
    (flattenRight T).rank ≤ r := by
  rcases hT with ⟨u, v, w, hT⟩
  let A : Matrix (I × J) (Fin r) F := fun ij s => u s ij.1 * v s ij.2
  let B : Matrix (Fin r) K F := fun s k => w s k
  have hEq : flattenRight T = A * B := by
    ext ij k
    rw [Matrix.mul_apply]
    simp only [flattenRight, A, B]
    rw [hT ij.1 ij.2 k]
  rw [hEq]
  refine (Matrix.rank_mul_le_left A B).trans ?_
  exact (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin r)

theorem not_cpRankAtMost_of_lt_rank_flattenLeft {F I J K : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] {r : ℕ} {T : Tensor3 F I J K}
    (hrank : r < (flattenLeft T).rank) : ¬ cpRankAtMost r T :=
  fun hT => not_le.mpr hrank (rank_flattenLeft_le_of_cpRankAtMost hT)

theorem not_cpRankAtMost_of_lt_rank_flattenRight {F I J K : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] {r : ℕ} {T : Tensor3 F I J K}
    (hrank : r < (flattenRight T).rank) : ¬ cpRankAtMost r T :=
  fun hT => not_le.mpr hrank (rank_flattenRight_le_of_cpRankAtMost hT)

/-! Dual-number-free finite-field Boolean-network / witness model -/

def BoolNetworkSatisfied {α κ : Type*} (factor : κ → α → Bool) (a : α) : Prop :=
  ∀ k : κ, factor k a = true

noncomputable def boolNetworkCount {α κ : Type*} [Fintype α] [Fintype κ]
    (factor : κ → α → Bool) : ℕ :=
  ∑ a : α, ∏ k : κ, if factor k a = true then 1 else 0

theorem boolNetworkCount_eq_natCard_satisfying {α κ : Type*} [Fintype α] [Fintype κ]
    (factor : κ → α → Bool) :
    boolNetworkCount factor =
      Nat.card {a : α // BoolNetworkSatisfied factor a} := by
  classical
  have hinner : ∀ a : α,
      (∏ k : κ, if factor k a = true then 1 else 0) =
        if BoolNetworkSatisfied factor a then 1 else 0 := by
    intro a
    by_cases h : BoolNetworkSatisfied factor a
    · have h1 : (if BoolNetworkSatisfied factor a then (1 : ℕ) else 0) = 1 := by
        simp [h]
      rw [h1]
      apply Finset.prod_eq_one
      intro k _
      simp [h k]
    · have hk : ∃ k, factor k a ≠ true := not_forall.mp h
      obtain ⟨k0, hk0⟩ := hk
      have hkfalse : factor k0 a = false := by
        cases hval : factor k0 a <;> simp_all
      have hprod : (∏ k : κ, if factor k a = true then 1 else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k0)
        simp [hkfalse]
      have h0 : (if BoolNetworkSatisfied factor a then (1 : ℕ) else 0) = 0 := by
        simp [h]
      rw [h0, hprod]
  unfold boolNetworkCount
  simp_rw [hinner]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem exists_satisfying_of_boolNetworkCount_pos {α κ : Type*} [Fintype α] [Fintype κ]
    (factor : κ → α → Bool) (h : 0 < boolNetworkCount factor) :
    ∃ a : α, BoolNetworkSatisfied factor a := by
  classical
  rw [boolNetworkCount_eq_natCard_satisfying] at h
  obtain ⟨⟨a, ha⟩, -⟩ := Nat.card_pos_iff.mp h
  exact ⟨a, ha⟩

theorem boolNetworkCount_pos_of_satisfied {α κ : Type*} [Fintype α] [Fintype κ]
    (factor : κ → α → Bool) (a : α) (ha : BoolNetworkSatisfied factor a) :
    0 < boolNetworkCount factor := by
  classical
  rw [boolNetworkCount_eq_natCard_satisfying]
  have : Nonempty {a : α // BoolNetworkSatisfied factor a} := ⟨⟨a, ha⟩⟩
  have : Finite {a : α // BoolNetworkSatisfied factor a} := inferInstance
  exact Nat.card_pos

theorem boolNetworkCount_pos_iff_exists {α κ : Type*} [Fintype α] [Fintype κ]
    (factor : κ → α → Bool) :
    0 < boolNetworkCount factor ↔ ∃ a : α, BoolNetworkSatisfied factor a :=
  ⟨exists_satisfying_of_boolNetworkCount_pos factor,
    fun ⟨a, ha⟩ => boolNetworkCount_pos_of_satisfied factor a ha⟩

structure BoolNetworkWitness {α κ : Type*} [Fintype α] [Fintype κ]
    (factor : κ → α → Bool) where
  assignment : α
  verified : BoolNetworkSatisfied factor assignment

theorem BoolNetworkWitness.count_pos {α κ : Type*} [Fintype α] [Fintype κ]
    {factor : κ → α → Bool} (w : BoolNetworkWitness factor) :
    0 < boolNetworkCount factor :=
  boolNetworkCount_pos_of_satisfied factor w.assignment w.verified

theorem nonempty_boolNetworkWitness_iff {α κ : Type*} [Fintype α] [Fintype κ]
    (factor : κ → α → Bool) :
    Nonempty (BoolNetworkWitness factor) ↔ 0 < boolNetworkCount factor :=
  ⟨fun ⟨w⟩ => w.count_pos,
    fun h => ⟨⟨Classical.choose (exists_satisfying_of_boolNetworkCount_pos factor h),
      Classical.choose_spec (exists_satisfying_of_boolNetworkCount_pos factor h)⟩⟩⟩

/-! ## Explicit Semaev `S_3` monomial CP decomposition -/

noncomputable def S3eval {R : Type*} [CommRing R] (a b x y z : R) : R :=
  (x - y) ^ 2 * z ^ 2 - 2 * ((x + y) * (x * y + a) + 2 * b) * z
    + ((x * y - a) ^ 2 - 4 * b * (x + y))

noncomputable def s3Coeff {R : Type*} [CommRing R] (a b : R) : Fin 13 → R :=
  ![1, -2*a, a^2, -4*b, -4*b, -2, -2, -2*a, -2*a, -4*b, 1, -2, 1]

def s3PowX : Fin 13 → ℕ := ![2,1,0,1,0,2,1,1,0,0,2,1,0]
def s3PowY : Fin 13 → ℕ := ![2,1,0,0,1,1,2,0,1,0,0,1,2]
def s3PowZ : Fin 13 → ℕ := ![0,0,0,0,0,1,1,1,1,1,2,2,2]

noncomputable def s3FactorX {R : Type*} [CommRing R] (a b : R) (s : Fin 13) (x : R) : R :=
  s3Coeff a b s * x ^ s3PowX s
noncomputable def s3FactorY {R : Type*} [CommRing R] (s : Fin 13) (y : R) : R :=
  y ^ s3PowY s
noncomputable def s3FactorZ {R : Type*} [CommRing R] (s : Fin 13) (z : R) : R :=
  z ^ s3PowZ s

theorem S3eval_eq_sum_factors {R : Type*} [CommRing R] (a b x y z : R) :
    S3eval a b x y z =
      ∑ s : Fin 13, s3FactorX a b s x * s3FactorY s y * s3FactorZ s z := by
  unfold S3eval
  repeat rw [Fin.sum_univ_succ]
  simp [s3FactorX, s3FactorY, s3FactorZ, s3Coeff, s3PowX, s3PowY, s3PowZ]
  ring

theorem S3eval_cpRankAtMost {F : Type*} [Field F] (a b : F) :
    cpRankAtMost 13 (fun x y z : F => S3eval a b x y z) := by
  refine ⟨s3FactorX a b, s3FactorY, s3FactorZ, ?_⟩
  intro x y z
  exact S3eval_eq_sum_factors a b x y z

theorem S3eval_flattenLeft_rank_le_three {F : Type*} [Field F] [Fintype F]
    (a b : F) :
    (flattenLeft (fun x y z : F => S3eval a b x y z)).rank ≤ 3 := by
  let A : Matrix F (F × F) F := flattenLeft (fun x y z : F => S3eval a b x y z)
  let P : Matrix F (Fin 3) F := fun x i =>
    match i with | 0 => 1 | 1 => x | 2 => x ^ 2
  let Q : Matrix (Fin 3) (F × F) F := fun i yz =>
    let y := yz.1
    let z := yz.2
    match i with
    | 0 => a ^ 2 - 2 * a * y * z - 4 * b * y - 4 * b * z + y ^ 2 * z ^ 2
    | 1 => -2 * (a * y + a * z + 2 * b + y ^ 2 * z + y * z ^ 2)
    | 2 => (y - z) ^ 2
  have hAQ : A = P * Q := by
    ext x yz
    rcases yz with ⟨y, z⟩
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_three, A, P, Q, flattenLeft, S3eval]
    ring
  rw [show (flattenLeft (fun x y z : F => S3eval a b x y z)) = A from rfl, hAQ]
  refine (Matrix.rank_mul_le_left P Q).trans ?_
  exact (Matrix.rank_le_card_width P).trans_eq (by simp)

theorem S3eval_flattenRight_rank_le_three {F : Type*} [Field F] [Fintype F]
    (a b : F) :
    (flattenRight (fun x y z : F => S3eval a b x y z)).rank ≤ 3 := by
  let A : Matrix (F × F) F F := flattenRight (fun x y z : F => S3eval a b x y z)
  let Q : Matrix (F × F) (Fin 3) F := fun ij t =>
    let x := ij.1
    let y := ij.2
    match t with
    | 0 => (x * y - a) ^ 2 - 4 * b * (x + y)
    | 1 => -2 * ((x + y) * (x * y + a) + 2 * b)
    | 2 => (x - y) ^ 2
  let P : Matrix (Fin 3) F F := fun t z =>
    match t with | 0 => 1 | 1 => z | 2 => z ^ 2
  have hAQ : A = Q * P := by
    ext xy z
    rcases xy with ⟨x, y⟩
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_three, A, P, Q, flattenRight, S3eval]
    ring
  rw [show (flattenRight (fun x y z : F => S3eval a b x y z)) = A from rfl, hAQ]
  refine (Matrix.rank_mul_le_left Q P).trans ?_
  exact (Matrix.rank_le_card_width Q).trans_eq (by simp)

/-! ## `S_4` pair-feature factorization and rank bound -/

def pairAeval {F : Type*} [CommRing F] (u v : F) : F := (u - v) ^ 2
def pairBeval {F : Type*} [CommRing F] (a b u v : F) : F :=
  -2 * ((u + v) * (u * v + a) + 2 * b)
def pairCeval {F : Type*} [CommRing F] (a b u v : F) : F :=
  (u * v - a) ^ 2 - 4 * b * (u + v)

noncomputable def S4eval {R : Type*} [CommRing R] (a b u v s r : R) : R :=
  let A1 := pairAeval u v
  let B1 := pairBeval a b u v
  let C1 := pairCeval a b u v
  let A2 := pairAeval s r
  let B2 := pairBeval a b s r
  let C2 := pairCeval a b s r
  (A1 * C2 - C1 * A2) ^ 2 - (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2)

noncomputable def S4pairMatrix {F : Type*} [Field F] (a b : F) :
    Matrix (F × F) (F × F) F :=
  fun p q => S4eval a b p.1 p.2 q.1 q.2

noncomputable def S4pairLeftFactor {F : Type*} [Field F] (a b : F) :
    Matrix (F × F) (Fin 6) F :=
  fun p k =>
    let A := pairAeval p.1 p.2
    let B := pairBeval a b p.1 p.2
    let C := pairCeval a b p.1 p.2
    match k with
    | 0 => A ^ 2 | 1 => A * C | 2 => C ^ 2 | 3 => A * B | 4 => B ^ 2 | 5 => B * C

noncomputable def S4pairRightFactor {F : Type*} [Field F] (a b : F) :
    Matrix (Fin 6) (F × F) F :=
  fun k q =>
    let A := pairAeval q.1 q.2
    let B := pairBeval a b q.1 q.2
    let C := pairCeval a b q.1 q.2
    match k with
    | 0 => C ^ 2 | 1 => -2 * A * C + B ^ 2 | 2 => A ^ 2
    | 3 => -B * C | 4 => A * C | 5 => -A * B

theorem S4pairMatrix_rank_le_six {F : Type*} [Field F] [Fintype F] (a b : F) :
    (S4pairMatrix a b).rank ≤ 6 := by
  have hEq : S4pairMatrix a b = S4pairLeftFactor a b * S4pairRightFactor a b := by
    ext p q
    rcases p with ⟨x0, x1⟩
    rcases q with ⟨x2, x3⟩
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_six, S4pairMatrix, S4pairLeftFactor, S4pairRightFactor,
      S4eval, pairAeval, pairBeval, pairCeval]
    ring
  rw [hEq]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans_eq (by simp)

/-! ## Normalized `S_5` pair-triple flattening rank ≤ 36 -/

noncomputable def S3poly {R : Type*} [CommRing R] (a b x0 x1 : R) : R[X] :=
  S3eval (C a) (C b) (C x0) (C x1) X
noncomputable def S4poly {R : Type*} [CommRing R] (a b x0 x1 x2 : R) : R[X] :=
  S4eval (C a) (C b) (C x0) (C x1) (C x2) X
noncomputable def S5evalFixed {R : Type*} [CommRing R] (a b x0 x1 x2 x3 x4 : R) : R :=
  Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2
noncomputable def S5fixedTensor {F : Type*} [Field F] (a b : F) :
    Tensor5 F F F F F F :=
  fun x0 x1 x2 x3 x4 => S5evalFixed a b x0 x1 x2 x3 x4

noncomputable def mixedSylvester {F : Type*} [Field F] (f0 f1 g : F[X]) (m : ℕ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) F :=
  let M := Polynomial.sylvester f0 g m 2
  M.updateCol (Fin.natAdd m 1)
    (fun r => Polynomial.sylvester f1 g m 2 r (Fin.natAdd m 1))

lemma det_updateCol_linear_sum {F ι : Type*} [Field F] [Fintype ι]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (j : Fin n)
    (c : ι → F) (v : ι → Fin n → F) :
    (A.updateCol j (fun r => ∑ i : ι, c i * v i r)).det =
      ∑ i : ι, c i * (A.updateCol j (v i)).det := by
  classical
  let s := (Finset.univ : Finset ι)
  have h : ∀ t : Finset ι,
      (A.updateCol j (fun r => ∑ i ∈ t, c i * v i r)).det =
        ∑ i ∈ t, c i * (A.updateCol j (v i)).det := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        rw [Matrix.det_eq_zero_of_column_eq_zero j]
        intro r; simp
    | insert a t ha ih =>
        have hvec : (fun r => ∑ i ∈ insert a t, c i * v i r) =
            (c a • v a) + (fun r => ∑ i ∈ t, c i * v i r) := by
          ext r; simp [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hvec, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
          ih, Finset.sum_insert ha]
  simpa [s] using h Finset.univ

lemma sylvester_col_right_linear {F ι : Type*} [Field F] [Fintype ι]
    (m : ℕ) (g : F[X]) (f : ι → F[X]) (l : ι → F)
    (r : Fin (m + 2)) (j : Fin 2) :
    (Polynomial.sylvester (∑ i : ι, Polynomial.C (l i) * f i) g m 2)
        r (Fin.natAdd m j) =
      ∑ i : ι, l i *
        (Polynomial.sylvester (f i) g m 2 r (Fin.natAdd m j)) := by
  classical
  simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
  split_ifs with h
  · simp [Finset.sum_apply]
  · simp

lemma sylvester_eq_updates {F ι : Type*} [Field F] [Fintype ι]
    (m : ℕ) (g : F[X]) (f : ι → F[X]) (l : ι → F) :
    Polynomial.sylvester (∑ i : ι, Polynomial.C (l i) * f i) g m 2 =
      ((Polynomial.sylvester (0 : F[X]) g m 2).updateCol (Fin.natAdd m 0)
        (fun r => ∑ i : ι, l i *
          (Polynomial.sylvester (f i) g m 2 r (Fin.natAdd m 0)))).updateCol
        (Fin.natAdd m 1)
        (fun r => ∑ i : ι, l i *
          (Polynomial.sylvester (f i) g m 2 r (Fin.natAdd m 1))) := by
  classical
  ext r c
  cases c using Fin.addCases with
  | left j =>
      have hc0 : (Fin.castAdd 2 j : Fin (m + 2)) ≠ Fin.natAdd m 0 := by
        intro h; have hv := congrArg Fin.val h; have hj := j.isLt
        simp [Fin.castAdd, Fin.natAdd] at hv; omega
      have hc1 : (Fin.castAdd 2 j : Fin (m + 2)) ≠ Fin.natAdd m 1 := by
        intro h; have hv := congrArg Fin.val h; have hj := j.isLt
        simp [Fin.castAdd, Fin.natAdd] at hv; omega
      simp [Polynomial.sylvester, hc0, hc1]
  | right j =>
      fin_cases j
      · simp [Polynomial.sylvester]
      · simp [Polynomial.sylvester]

lemma resultant_linear_combo_left {F ι : Type*} [Field F] [Fintype ι]
    (m : ℕ) (g : F[X]) (f : ι → F[X]) (l : ι → F) :
    Polynomial.resultant (∑ i : ι, Polynomial.C (l i) * f i) g m 2 =
      ∑ i : ι, ∑ j : ι, l i * l j *
        (mixedSylvester (f i) (f j) g m).det := by
  classical
  let c0 : Fin (m + 2) := Fin.natAdd m 0
  let c1 : Fin (m + 2) := Fin.natAdd m 1
  have hc01 : c0 ≠ c1 := by
    intro h; have hv := congrArg Fin.val h; simp [c0, c1, Fin.natAdd] at hv
  let A : Matrix (Fin (m + 2)) (Fin (m + 2)) F :=
    Polynomial.sylvester (0 : F[X]) g m 2
  let u0 : Fin (m + 2) → F := fun r => ∑ i : ι, l i *
    (Polynomial.sylvester (f i) g m 2 r c0)
  let u1 : Fin (m + 2) → F := fun r => ∑ i : ι, l i *
    (Polynomial.sylvester (f i) g m 2 r c1)
  let v0 : ι → Fin (m + 2) → F := fun i r =>
    Polynomial.sylvester (f i) g m 2 r c0
  let v1 : ι → Fin (m + 2) → F := fun i r =>
    Polynomial.sylvester (f i) g m 2 r c1
  have hM : Polynomial.sylvester (∑ i : ι, Polynomial.C (l i) * f i) g m 2 =
      (A.updateCol c1 u1).updateCol c0 u0 := by
    rw [sylvester_eq_updates, Matrix.updateCol_comm A hc01]
  rw [Polynomial.resultant, hM]
  let B := A.updateCol c1 u1
  have h0 : (B.updateCol c0 u0).det =
      ∑ i : ι, l i * (B.updateCol c0 (v0 i)).det := by
    simpa [u0, v0] using det_updateCol_linear_sum B c0 l v0
  rw [h0]
  apply Finset.sum_congr rfl
  intro i _
  have hcomm : B.updateCol c0 (v0 i) =
      (A.updateCol c0 (v0 i)).updateCol c1 u1 := by
    simp only [B, Matrix.updateCol_comm A hc01]
  rw [hcomm]
  have h1 : (((A.updateCol c0 (v0 i)).updateCol c1
      (fun r => ∑ j : ι, l j * v1 j r))).det =
      ∑ j : ι, l j * (((A.updateCol c0 (v0 i)).updateCol c1 (v1 j)).det) := by
    simpa [u1, v1] using
      det_updateCol_linear_sum (A.updateCol c0 (v0 i)) c1 l v1
  rw [h1, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc]
  congr 1
  congr 1
  unfold mixedSylvester
  ext r c
  cases c using Fin.addCases with
  | left k =>
      have hc0 : (Fin.castAdd 2 k : Fin (m + 2)) ≠ c0 := by
        intro h; have hv := congrArg Fin.val h; have hk := k.isLt
        simp [c0, Fin.castAdd, Fin.natAdd] at hv; omega
      have hc1 : (Fin.castAdd 2 k : Fin (m + 2)) ≠ c1 := by
        intro h; have hv := congrArg Fin.val h; have hk := k.isLt
        simp [c1, Fin.castAdd, Fin.natAdd] at hv; omega
      simp [A, Polynomial.sylvester, c0, c1, hc0, hc1]
  | right k =>
      fin_cases k
      · simp [A, v0, v1, c0, c1, Fin.natAdd]
      · simp [A, v0, v1, c0, c1, Fin.natAdd]

noncomputable def s4PolyRightFeature {F : Type*} [Field F]
    (a b x2 : F) : Fin 6 → Polynomial F :=
  let A2 : Polynomial F := (Polynomial.C x2 - Polynomial.X) ^ 2
  let B2 : Polynomial F :=
    -2 * ((Polynomial.C x2 + Polynomial.X) *
      (Polynomial.C x2 * Polynomial.X + Polynomial.C a) + 2 * Polynomial.C b)
  let C2 : Polynomial F :=
    (Polynomial.C x2 * Polynomial.X - Polynomial.C a) ^ 2 -
      4 * Polynomial.C b * (Polynomial.C x2 + Polynomial.X)
  ![C2 ^ 2, -2 * A2 * C2 + B2 ^ 2, A2 ^ 2, -B2 * C2, A2 * C2, -A2 * B2]

lemma S4eval_pair_feature_ring {R : Type*} [CommRing R]
    (a b u v s r : R) :
    S4eval a b u v s r =
      let A1 := pairAeval u v
      let B1 := pairBeval a b u v
      let C1 := pairCeval a b u v
      let A2 := pairAeval s r
      let B2 := pairBeval a b s r
      let C2 := pairCeval a b s r
      A1 ^ 2 * C2 ^ 2 + A1 * C1 * (-2 * A2 * C2 + B2 ^ 2) +
        C1 ^ 2 * A2 ^ 2 + A1 * B1 * (-B2 * C2) +
        B1 ^ 2 * (A2 * C2) + B1 * C1 * (-A2 * B2) := by
  unfold S4eval pairAeval pairBeval pairCeval
  ring

set_option maxRecDepth 4096 in
lemma S4poly_eq_sum_pairFeature {F : Type*} [Field F]
    (a b x0 x1 x2 : F) :
    S4poly a b x0 x1 x2 =
      ∑ k : Fin 6,
        Polynomial.C (S4pairLeftFactor a b (x0, x1) k) *
          s4PolyRightFeature a b x2 k := by
  rw [show S4poly a b x0 x1 x2 =
      S4eval (Polynomial.C a) (Polynomial.C b)
        (Polynomial.C x0) (Polynomial.C x1) (Polynomial.C x2) Polynomial.X
      from rfl]
  rw [S4eval_pair_feature_ring]
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, S4pairLeftFactor, s4PolyRightFeature]
  simp only [pairAeval, pairBeval, pairCeval,
    Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow,
    Polynomial.C_neg, Polynomial.C_ofNat]

noncomputable def S5fixedPairLeftMatrix {F : Type*} [Field F] (a b : F) :
    Matrix (F × F) (Fin 6 × Fin 6) F :=
  fun p kl => S4pairLeftFactor a b p kl.1 * S4pairLeftFactor a b p kl.2

noncomputable def S5fixedPairRightMatrix {F : Type*} [Field F] (a b : F) :
    Matrix (Fin 6 × Fin 6) (F × F × F) F :=
  fun kl q =>
    (mixedSylvester (s4PolyRightFeature a b q.1 kl.1)
      (s4PolyRightFeature a b q.1 kl.2)
      (S3poly a b q.2.1 q.2.2) 4).det

set_option maxRecDepth 4096 in
theorem S5fixedTensor_flattenPairTriple_factor {F : Type*} [Field F]
    (a b : F) :
    flattenPairTriple (S5fixedTensor a b) =
      S5fixedPairLeftMatrix a b * S5fixedPairRightMatrix a b := by
  ext p q
  rcases p with ⟨x0, x1⟩
  rcases q with ⟨x2, x3, x4⟩
  rw [Matrix.mul_apply]
  dsimp only [flattenPairTriple, S5fixedTensor, S5evalFixed,
    S5fixedPairLeftMatrix, S5fixedPairRightMatrix]
  rw [S4poly_eq_sum_pairFeature a b x0 x1 x2]
  rw [resultant_linear_combo_left 4 (S3poly a b x3 x4)
    (fun k => s4PolyRightFeature a b x2 k)
    (fun k => S4pairLeftFactor a b (x0, x1) k)]
  rw [← Fintype.sum_prod_type']

theorem S5fixedTensor_flattenPairTriple_rank_le_36 {F : Type*} [Field F]
    [Fintype F] (a b : F) :
    (flattenPairTriple (S5fixedTensor a b)).rank ≤ 36 := by
  rw [S5fixedTensor_flattenPairTriple_factor]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  have hle := Matrix.rank_le_card_width (S5fixedPairLeftMatrix a b)
  simpa using hle

/-! ## Generic multivariate degree-16 pair-vs-quadruple bound (S6 rank ≤ 289) -/

noncomputable def degreeSixPairMatrix {F : Type*} [Field F]
    (P : MvPolynomial (Fin 6) F) :
    Matrix (F × F) (F × F × F × F) F :=
  fun p q => MvPolynomial.eval ![p.1, p.2, q.1, q.2.1, q.2.2.1, q.2.2.2] P

noncomputable def degreeSixPairCoeff {F : Type*} [Field F]
    (P : MvPolynomial (Fin 6) F) (i j : ℕ) : MvPolynomial (Fin 4) F :=
  ((MvPolynomial.finSuccEquiv F 4
      ((MvPolynomial.finSuccEquiv F 5 P).coeff i)).coeff j)

noncomputable def degreeSixPairLeftMatrix {F : Type*} [Field F] :
    Matrix (F × F) (Fin 17 × Fin 17) F :=
  fun p ij => p.1 ^ (ij.1 : ℕ) * p.2 ^ (ij.2 : ℕ)

noncomputable def degreeSixPairRightMatrix {F : Type*} [Field F]
    (P : MvPolynomial (Fin 6) F) :
    Matrix (Fin 17 × Fin 17) (F × F × F × F) F :=
  fun ij q => MvPolynomial.eval ![q.1, q.2.1, q.2.2.1, q.2.2.2]
    (degreeSixPairCoeff P ij.1 ij.2)

set_option maxRecDepth 4096 in
theorem degreeSixPairMatrix_factor {F : Type*} [Field F]
    (P : MvPolynomial (Fin 6) F)
    (hdeg : ∀ i : Fin 6, MvPolynomial.degreeOf i P ≤ 16) :
    degreeSixPairMatrix P =
      degreeSixPairLeftMatrix (F := F) * degreeSixPairRightMatrix P := by
  ext p q
  rcases p with ⟨x0, x1⟩
  rcases q with ⟨x2, x3, x4, x5⟩
  change MvPolynomial.eval ![x0, x1, x2, x3, x4, x5] P =
    (degreeSixPairLeftMatrix (F := F) * degreeSixPairRightMatrix P)
      (x0, x1) (x2, x3, x4, x5)
  rw [Matrix.mul_apply]
  unfold degreeSixPairLeftMatrix degreeSixPairRightMatrix
  dsimp only
  let g : Fin 17 → Fin 17 → F := fun i j =>
    x0 ^ (i : ℕ) * x1 ^ (j : ℕ) *
      MvPolynomial.eval ![x2, x3, x4, x5] (degreeSixPairCoeff P i j)
  have hsum : (∑ ij : Fin 17 × Fin 17,
      x0 ^ (ij.1 : ℕ) * x1 ^ (ij.2 : ℕ) *
        MvPolynomial.eval ![x2, x3, x4, x5] (degreeSixPairCoeff P ij.1 ij.2)) =
      ∑ i : Fin 17, ∑ j : Fin 17, g i j := by
    simpa only [g] using (Fintype.sum_prod_type' g)
  rw [hsum]
  let s : Fin 5 → F := ![x1, x2, x3, x4, x5]
  let s2 : Fin 4 → F := ![x2, x3, x4, x5]
  let f : Polynomial (MvPolynomial (Fin 5) F) := MvPolynomial.finSuccEquiv F 5 P
  have h1 := MvPolynomial.eval_eq_eval_mv_eval' (R := F) (n := 5) s x0 P
  have hcons : (Fin.cons x0 s : Fin 6 → F) = ![x0, x1, x2, x3, x4, x5] := by
    funext i; fin_cases i <;> simp [s]
  rw [hcons] at h1
  rw [h1]
  have hdegBound : f.natDegree < 17 := by
    rw [show f.natDegree = MvPolynomial.degreeOf 0 P from
      MvPolynomial.natDegree_finSuccEquiv P]
    exact lt_of_le_of_lt (hdeg 0) (by norm_num)
  let fEval : Polynomial F := Polynomial.map (MvPolynomial.eval s) f
  have hdegEval : fEval.natDegree < 17 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le hdegBound
  rw [Polynomial.eval_eq_sum_range' hdegEval x0]
  rw [← Fin.sum_univ_eq_sum_range (n := 17)
    (fun i : ℕ => fEval.coeff i * x0 ^ i)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [fEval]
  rw [MvPolynomial.coeff_eval_eq_eval_coeff]
  let fi : Polynomial (MvPolynomial (Fin 4) F) :=
    MvPolynomial.finSuccEquiv F 4 (f.coeff i)
  have hscons : s = Fin.cons x1 s2 := by
    funext k; fin_cases k <;> rfl
  have h2 := MvPolynomial.eval_eq_eval_mv_eval' (R := F) (n := 4) s2 x1 (f.coeff i)
  rw [← hscons] at h2
  rw [h2]
  have hdeg2Bound : fi.natDegree < 17 := by
    rw [show fi.natDegree = MvPolynomial.degreeOf 0 (f.coeff i) from
      MvPolynomial.natDegree_finSuccEquiv (f.coeff i)]
    have hcoeff := MvPolynomial.degreeOf_coeff_finSuccEquiv P (0 : Fin 5) i
    exact lt_of_le_of_lt (hcoeff.trans (hdeg (Fin.succ (0 : Fin 5)))) (by norm_num)
  let fiEval : Polynomial F := Polynomial.map (MvPolynomial.eval s2) fi
  have hdeg2Eval : fiEval.natDegree < 17 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le hdeg2Bound
  rw [Polynomial.eval_eq_sum_range' hdeg2Eval x1]
  rw [← Fin.sum_univ_eq_sum_range (n := 17)
    (fun j : ℕ => fiEval.coeff j * x1 ^ j)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change (fiEval.coeff j * x1 ^ (j : ℕ)) * x0 ^ (i : ℕ) = _
  dsimp only [fiEval, g]
  rw [MvPolynomial.coeff_eval_eq_eval_coeff]
  dsimp only [fi, degreeSixPairCoeff]
  ring

theorem degreeSixPairMatrix_rank_le_289 {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin 6) F)
    (hdeg : ∀ i : Fin 6, MvPolynomial.degreeOf i P ≤ 16) :
    (degreeSixPairMatrix P).rank ≤ 289 := by
  rw [degreeSixPairMatrix_factor P hdeg]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  have hle := Matrix.rank_le_card_width (degreeSixPairLeftMatrix (F := F))
  simpa using hle

/-! ## Finite-field Boolean-network instances -/

noncomputable def semaevS3Factor {F : Type*} [Field F] [DecidableEq F]
    (a b : F) : Unit → (Fin 3 → F) → Bool :=
  fun _ x => decide (S3eval a b (x 0) (x 1) (x 2) = 0)

theorem semaevS3_boolNetworkCount_pos_iff {F : Type*} [Field F] [DecidableEq F]
    [Fintype F] (a b : F) :
    0 < boolNetworkCount (semaevS3Factor a b) ↔
      ∃ x : Fin 3 → F, S3eval a b (x 0) (x 1) (x 2) = 0 := by
  rw [boolNetworkCount_pos_iff_exists]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by simpa [semaevS3Factor] using hx ()⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun _ => by simpa [semaevS3Factor] using hx⟩

noncomputable def semaevS4CommonRootFactor {F : Type*} [Field F] [DecidableEq F]
    (a b u v s r : F) : Fin 2 → F → Bool
  | 0, t => decide (S3eval a b u v t = 0)
  | 1, t => decide (S3eval a b s r t = 0)

theorem semaevS4_commonRoot_factor_pos_iff {F : Type*} [Field F] [DecidableEq F]
    [Fintype F] (a b u v s r : F) :
    0 < boolNetworkCount (semaevS4CommonRootFactor a b u v s r) ↔
      ∃ t : F, S3eval a b u v t = 0 ∧ S3eval a b s r t = 0 := by
  rw [boolNetworkCount_pos_iff_exists]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := ht 0
    have h1 := ht 1
    exact ⟨t, by simpa [semaevS4CommonRootFactor] using h0,
      by simpa [semaevS4CommonRootFactor] using h1⟩
  · rintro ⟨t, h0, h1⟩
    refine ⟨t, ?_⟩
    intro k
    fin_cases k <;> simp [semaevS4CommonRootFactor, h0, h1]

noncomputable def semaevS5CommonRootFactor {F : Type*} [Field F] [DecidableEq F]
    (a b x0 x1 x2 x3 x4 : F) : Fin 2 → F → Bool
  | 0, t => decide (S4eval a b x0 x1 x2 t = 0)
  | 1, t => decide (S3eval a b x3 x4 t = 0)

theorem semaevS5_commonRoot_factor_pos_iff {F : Type*} [Field F] [DecidableEq F]
    [Fintype F] (a b x0 x1 x2 x3 x4 : F) :
    0 < boolNetworkCount (semaevS5CommonRootFactor a b x0 x1 x2 x3 x4) ↔
      ∃ t : F, S4eval a b x0 x1 x2 t = 0 ∧ S3eval a b x3 x4 t = 0 := by
  rw [boolNetworkCount_pos_iff_exists]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := ht 0
    have h1 := ht 1
    exact ⟨t, by simpa [semaevS5CommonRootFactor] using h0,
      by simpa [semaevS5CommonRootFactor] using h1⟩
  · rintro ⟨t, h0, h1⟩
    refine ⟨t, ?_⟩
    intro k
    fin_cases k <;> simp [semaevS5CommonRootFactor, h0, h1]

noncomputable def semaevS6Factor {F : Type*} [Field F] [DecidableEq F]
    (P : MvPolynomial (Fin 6) F) : Unit → (Fin 6 → F) → Bool :=
  fun _ x => decide (MvPolynomial.eval x P = 0)

theorem semaevS6_factor_pos_iff {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    (P : MvPolynomial (Fin 6) F) :
    0 < boolNetworkCount (semaevS6Factor P) ↔
      ∃ x : Fin 6 → F, MvPolynomial.eval x P = 0 := by
  rw [boolNetworkCount_pos_iff_exists]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by simpa [semaevS6Factor] using hx ()⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun _ => by simpa [semaevS6Factor] using hx⟩

end SemaevTensorBarrier
