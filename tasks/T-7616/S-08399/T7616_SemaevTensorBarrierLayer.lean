import Mathlib

open scoped BigOperators
open Polynomial
open WeierstrassCurve

namespace SemaevTensorBarrier

abbrev Tensor3 (F I J K : Type*) := I → J → K → F
abbrev Tensor4 (F I J K L : Type*) := I → J → K → L → F
abbrev Tensor5 (F I J K L M : Type*) := I → J → K → L → M → F

def cpRankAtMost {F I J K : Type*} [Field F] (r : ℕ) (T : Tensor3 F I J K) : Prop :=
  ∃ u : Fin r → I → F, ∃ v : Fin r → J → F, ∃ w : Fin r → K → F,
    ∀ i j k, T i j k = ∑ s : Fin r, u s i * v s j * w s k

def cpRank4AtMost {F I J K L : Type*} [Field F] (r : ℕ)
    (T : Tensor4 F I J K L) : Prop :=
  ∃ u : Fin r → I → F, ∃ v : Fin r → J → F, ∃ w : Fin r → K → F,
    ∃ z : Fin r → L → F,
      ∀ i j k l, T i j k l = ∑ s : Fin r, u s i * v s j * w s k * z s l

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

theorem rank_flattenPair_le_of_cpRank4AtMost {F I J K L : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] {r : ℕ}
    {T : Tensor4 F I J K L} (hT : cpRank4AtMost r T) :
    (flattenPair T).rank ≤ r := by
  rcases hT with ⟨u, v, w, z, hT⟩
  let A : Matrix (I × J) (Fin r) F := fun ij s => u s ij.1 * v s ij.2
  let B : Matrix (Fin r) (K × L) F := fun s kl => w s kl.1 * z s kl.2
  have hEq : flattenPair T = A * B := by
    ext ij kl
    rw [Matrix.mul_apply]
    simp only [flattenPair, A, B]
    rw [hT ij.1 ij.2 kl.1 kl.2]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hEq]
  refine (Matrix.rank_mul_le_left A B).trans ?_
  exact (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin r)

theorem not_cpRank4AtMost_of_lt_rank_flattenPair {F I J K L : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] {r : ℕ}
    {T : Tensor4 F I J K L} (hrank : r < (flattenPair T).rank) :
    ¬ cpRank4AtMost r T :=
  fun hT => not_le.mpr hrank (rank_flattenPair_le_of_cpRank4AtMost hT)

theorem rank_flattenPairTriple_le_of_cpRank5AtMost {F I J K L M : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] {r : ℕ}
    {T : Tensor5 F I J K L M} (hT : cpRank5AtMost r T) :
    (flattenPairTriple T).rank ≤ r := by
  rcases hT with ⟨u, v, w, z, q, hT⟩
  let A : Matrix (I × J) (Fin r) F := fun ij s => u s ij.1 * v s ij.2
  let B : Matrix (Fin r) (K × L × M) F :=
    fun s klm => w s klm.1 * z s klm.2.1 * q s klm.2.2
  have hEq : flattenPairTriple T = A * B := by
    ext ij klm
    rw [Matrix.mul_apply]
    simp only [flattenPairTriple, A, B]
    rw [hT ij.1 ij.2 klm.1 klm.2.1 klm.2.2]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hEq]
  refine (Matrix.rank_mul_le_left A B).trans ?_
  exact (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin r)

theorem not_cpRank5AtMost_of_lt_rank_flattenPairTriple
    {F I J K L M : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] {r : ℕ}
    {T : Tensor5 F I J K L M} (hrank : r < (flattenPairTriple T).rank) :
    ¬ cpRank5AtMost r T :=
  fun hT => not_le.mpr hrank (rank_flattenPairTriple_le_of_cpRank5AtMost hT)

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

theorem S4eval_flattenPair_rank_le_six {F : Type*} [Field F] [Fintype F]
    (a b : F) :
    (flattenPair (fun u v s r : F => S4eval a b u v s r)).rank ≤ 6 := by
  change (S4pairMatrix a b).rank ≤ 6
  exact S4pairMatrix_rank_le_six a b

theorem quadratic_resultant_eq_zero_of_common_root {F : Type*} [Field F]
    (A1 B1 C1 A2 B2 C2 t : F)
    (hf : A1 * t ^ 2 + B1 * t + C1 = 0)
    (hg : A2 * t ^ 2 + B2 * t + C2 = 0) :
    (A1 * C2 - C1 * A2) ^ 2 -
      (A1 * B2 - B1 * A2) * (B1 * C2 - C1 * B2) = 0 := by
  let P := A1 * A2 * B2 * t - A1 * A2 * C2 + A1 * B2 ^ 2 -
    A2 ^ 2 * B1 * t + A2 ^ 2 * C1 - A2 * B1 * B2
  let Q := -A1 ^ 2 * B2 * t + A1 ^ 2 * C2 + A1 * A2 * B1 * t -
    A1 * A2 * C1 - A1 * B1 * B2 + A2 * B1 ^ 2
  linear_combination P * hf + Q * hg

theorem S4eval_eq_zero_of_S3eval_common_root {F : Type*} [Field F]
    (a b u v s r t : F)
    (hf : S3eval a b u v t = 0)
    (hg : S3eval a b s r t = 0) :
    S4eval a b u v s r = 0 := by
  unfold S4eval
  refine quadratic_resultant_eq_zero_of_common_root
    (pairAeval u v) (pairBeval a b u v) (pairCeval a b u v)
    (pairAeval s r) (pairBeval a b s r) (pairCeval a b s r) t ?_ ?_
  · unfold S3eval at hf
    unfold pairAeval pairBeval pairCeval
    linear_combination hf
  · unfold S3eval at hg
    unfold pairAeval pairBeval pairCeval
    linear_combination hg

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

@[simp] lemma eval_S3poly {R : Type*} [CommRing R] (a b x0 x1 t : R) :
    (S3poly a b x0 x1).eval t = S3eval a b x0 x1 t := by
  unfold S3poly S3eval
  simp [Polynomial.eval_C, Polynomial.eval_X]

@[simp] lemma eval_S4poly {R : Type*} [CommRing R] (a b x0 x1 x2 t : R) :
    (S4poly a b x0 x1 x2).eval t = S4eval a b x0 x1 x2 t := by
  unfold S4poly S4eval pairAeval pairBeval pairCeval
  simp [Polynomial.eval_C, Polynomial.eval_X]

lemma S4poly_natDegree_le_four_general {F : Type*} [Field F]
    (a b x0 x1 x2 : F) :
    (S4poly a b x0 x1 x2).natDegree ≤ 4 := by
  let A1 : Polynomial F := (C x0 - C x1) ^ 2
  let B1 : Polynomial F :=
    -2 * ((C x0 + C x1) * (C x0 * C x1 + C a) + 2 * C b)
  let C1 : Polynomial F :=
    (C x0 * C x1 - C a) ^ 2 - 4 * C b * (C x0 + C x1)
  let A2 : Polynomial F := (C x2 - X) ^ 2
  let B2 : Polynomial F :=
    -2 * ((C x2 + X) * (C x2 * X + C a) + 2 * C b)
  let C2 : Polynomial F :=
    (C x2 * X - C a) ^ 2 - 4 * C b * (C x2 + X)
  let P : Polynomial F := A1 * C2 - C1 * A2
  let Q : Polynomial F := A1 * B2 - B1 * A2
  let R : Polynomial F := B1 * C2 - C1 * B2
  have hP : P.natDegree ≤ 2 := by
    dsimp only [P, A1, B1, C1, A2, B2, C2]
    compute_degree!
  have hQ : Q.natDegree ≤ 2 := by
    dsimp only [Q, A1, B1, C1, A2, B2, C2]
    compute_degree!
  have hR : R.natDegree ≤ 2 := by
    dsimp only [R, A1, B1, C1, A2, B2, C2]
    compute_degree!
  have hEq : S4poly a b x0 x1 x2 = P ^ 2 - Q * R := by
    unfold S4poly S4eval pairAeval pairBeval pairCeval
    dsimp only [P, Q, R, A1, B1, C1, A2, B2, C2]
  rw [hEq]
  have hP2 : (P ^ 2).natDegree ≤ 4 := by
    calc (P ^ 2).natDegree ≤ 2 * P.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 4 := by omega
  have hQR : (Q * R).natDegree ≤ 4 := by
    calc (Q * R).natDegree ≤ Q.natDegree + R.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 4 := by omega
  calc (P ^ 2 - Q * R).natDegree ≤ max (P ^ 2).natDegree (Q * R).natDegree :=
        Polynomial.natDegree_sub_le _ _
    _ ≤ 4 := max_le hP2 hQR

lemma S3poly_eq_formula {R : Type*} [CommRing R] (a b x0 x1 : R) :
    S3poly a b x0 x1 =
      C ((x0 - x1) ^ 2) * X ^ 2 +
        C (-2 * ((x0 + x1) * (x0 * x1 + a) + 2 * b)) * X +
        C ((x0 * x1 - a) ^ 2 - 4 * b * (x0 + x1)) := by
  unfold S3poly S3eval
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg]
  grind

lemma S3poly_natDegree_le_two_general {F : Type*} [Field F]
    (a b x0 x1 : F) :
    (S3poly a b x0 x1).natDegree ≤ 2 := by
  rw [S3poly_eq_formula]
  compute_degree!

lemma resultant_inflated_eq_mul_resultant {F : Type*} [Field F]
    (f g : Polynomial F) (m n : ℕ)
    (hfm : f.natDegree ≤ m) (hgn : g.natDegree ≤ n) :
    Polynomial.resultant f g m n =
      (-1) ^ (g.natDegree * (m - f.natDegree)) *
        g.coeff g.natDegree ^ (m - f.natDegree) *
        f.coeff m ^ (n - g.natDegree) * Polynomial.resultant f g := by
  have hleft : Polynomial.resultant f g m g.natDegree =
      (-1) ^ (g.natDegree * (m - f.natDegree)) *
        g.coeff g.natDegree ^ (m - f.natDegree) * Polynomial.resultant f g := by
    rw [show m = f.natDegree + (m - f.natDegree) from
      (Nat.add_sub_of_le hfm).symm]
    rw [Polynomial.resultant_add_left_deg (f := f) (g := g)
      (m := f.natDegree) (n := g.natDegree) (k := m - f.natDegree) le_rfl]
    simp only [Nat.add_sub_cancel_left]
  rw [show n = g.natDegree + (n - g.natDegree) from
    (Nat.add_sub_of_le hgn).symm]
  rw [Polynomial.resultant_add_right_deg (f := f) (g := g)
    (m := m) (n := g.natDegree) (k := n - g.natDegree) le_rfl]
  rw [hleft]
  have hsub : g.natDegree + (n - g.natDegree) - g.natDegree =
      n - g.natDegree := by omega
  rw [hsub]
  grind

lemma resultant_eq_zero_of_common_root {K : Type*} [Field K]
    (f g : Polynomial K) (t : K) (hf : f.eval t = 0) (hg : g.eval t = 0)
    (hnotboth : f ≠ 0 ∨ g ≠ 0) :
    Polynomial.resultant f g = 0 := by
  by_cases hf0 : f = 0
  · have hg0 : g ≠ 0 := by
      rcases hnotboth with h | h
      · exact absurd hf0 h
      · exact h
    have hpos : 0 < g.natDegree := by
      by_contra hnonpos
      have hzero : g.natDegree = 0 := Nat.eq_zero_of_not_pos hnonpos
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hzero
      have hgc : g = Polynomial.C c := hc.symm
      rw [hgc] at hg hg0
      simp only [Polynomial.eval_C] at hg
      subst c
      exact hg0 (by simp)
    subst f
    rw [Polynomial.resultant_zero_left]
    simp [hpos.ne']
  · have hnotcop : ¬ IsCoprime f g := by
      intro hcop
      rcases hcop with ⟨u, v, huv⟩
      have heval := congrArg (Polynomial.eval t) huv
      simp [hf, hg] at heval
    exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnotcop⟩

theorem S5evalFixed_eq_zero_of_common_root {F : Type*} [Field F]
    (a b x0 x1 x2 x3 x4 t : F)
    (h4 : S4eval a b x0 x1 x2 t = 0)
    (h3 : S3eval a b x3 x4 t = 0) :
    S5evalFixed a b x0 x1 x2 x3 x4 = 0 := by
  unfold S5evalFixed
  by_cases hf0 : S4poly a b x0 x1 x2 = 0
  · rw [hf0, Polynomial.resultant_zero_left]
    norm_num
  · by_cases hg0 : S3poly a b x3 x4 = 0
    · rw [hg0, Polynomial.resultant_zero_right]
      norm_num
    · have hf : (S4poly a b x0 x1 x2).eval t = 0 := by simpa using h4
      have hg : (S3poly a b x3 x4).eval t = 0 := by simpa using h3
      have hres : Polynomial.resultant (S4poly a b x0 x1 x2) (S3poly a b x3 x4) = 0 :=
        resultant_eq_zero_of_common_root _ _ t hf hg (Or.inl hf0)
      rw [resultant_inflated_eq_mul_resultant
        (S4poly a b x0 x1 x2) (S3poly a b x3 x4) 4 2
        (S4poly_natDegree_le_four_general a b x0 x1 x2)
        (S3poly_natDegree_le_two_general a b x3 x4), hres]
      ring

noncomputable def S5polyFixed {F : Type*} [Field F]
    (a b x0 x1 x2 x3 : F) : Polynomial F :=
  Polynomial.resultant
    (S4poly (Polynomial.C a) (Polynomial.C b)
      (Polynomial.C x0) (Polynomial.C x1) (Polynomial.C x2))
    (S3poly (Polynomial.C a) (Polynomial.C b)
      (Polynomial.C x3) (Polynomial.X : Polynomial F)) 4 2

noncomputable def S6evalFixed {F : Type*} [Field F]
    (a b x0 x1 x2 x3 x4 x5 : F) : F :=
  Polynomial.resultant (S5polyFixed a b x0 x1 x2 x3) (S3poly a b x4 x5)

lemma eval_S5polyFixed {F : Type*} [Field F]
    (a b x0 x1 x2 x3 t : F) :
    (S5polyFixed a b x0 x1 x2 x3).eval t =
      S5evalFixed a b x0 x1 x2 x3 t := by
  unfold S5polyFixed S5evalFixed
  have h := Polynomial.resultant_map_map
    (S4poly (Polynomial.C a) (Polynomial.C b)
      (Polynomial.C x0) (Polynomial.C x1) (Polynomial.C x2))
    (S3poly (Polynomial.C a) (Polynomial.C b)
      (Polynomial.C x3) (Polynomial.X : Polynomial F)) 4 2
    (Polynomial.evalRingHom t)
  change (Polynomial.evalRingHom t)
    ((S4poly (Polynomial.C a) (Polynomial.C b)
      (Polynomial.C x0) (Polynomial.C x1) (Polynomial.C x2)).resultant
      (S3poly (Polynomial.C a) (Polynomial.C b)
        (Polynomial.C x3) (Polynomial.X : Polynomial F)) 4 2) = _
  rw [← h]
  congr 2
  · unfold S4poly S4eval pairAeval pairBeval pairCeval
    simp [Polynomial.map_C, Polynomial.map_X]
  · unfold S3poly S3eval
    simp [Polynomial.map_C, Polynomial.map_X]

theorem S6evalFixed_eq_zero_of_common_root {F : Type*} [Field F]
    (a b x0 x1 x2 x3 x4 x5 t : F)
    (hnotboth : S5polyFixed a b x0 x1 x2 x3 ≠ 0 ∨
      S3poly a b x4 x5 ≠ 0)
    (h5 : (S5polyFixed a b x0 x1 x2 x3).eval t = 0)
    (h3 : (S3poly a b x4 x5).eval t = 0) :
    S6evalFixed a b x0 x1 x2 x3 x4 x5 = 0 := by
  unfold S6evalFixed
  exact resultant_eq_zero_of_common_root _ _ t h5 h3 hnotboth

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

def shortCurveGen (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

lemma shortCurveGen_negY {F : Type*} [Field F] (a b x y : F) :
    Affine.negY (shortCurveGen F a b) x y = -y := by
  simp [shortCurveGen, Affine.negY]

def signedPoint {F : Type*} [Field F] {W : Affine F} (s : Bool) (P : Affine.Point W) :
    Affine.Point W :=
  if s then P else -P

@[simp] lemma signedPoint_true {F : Type*} [Field F] {W : Affine F} (P : Affine.Point W) :
    signedPoint true P = P := rfl

@[simp] lemma signedPoint_false {F : Type*} [Field F] {W : Affine F} (P : Affine.Point W) :
    signedPoint false P = -P := rfl

lemma signedPoint_some {F : Type*} [Field F]
    {W : Affine F} {x y : F} (hns : Affine.Nonsingular W x y) (s : Bool) :
    ∃ (y' : F) (hns' : Affine.Nonsingular W x y'),
      signedPoint s (Affine.Point.some x y hns) = Affine.Point.some x y' hns' := by
  cases s with
  | false =>
      refine ⟨Affine.negY W x y, (Affine.nonsingular_neg x y).mpr hns, ?_⟩
      simp [signedPoint, Affine.Point.neg_some]
  | true =>
      exact ⟨y, hns, by simp [signedPoint]⟩

def affineX {F : Type*} [Field F] {W : Affine F} : Affine.Point W → F
  | 0 => 0
  | Affine.Point.some x _ _ => x

lemma shortCurve_slope_eq {F : Type*} [Field F] [DecidableEq F]
    (a b x0 x1 y0 y1 : F) (hx : x0 ≠ x1) :
    Affine.slope (shortCurveGen F a b) x0 x1 y0 y1 =
      (y1 - y0) / (x1 - x0) := by
  rw [Affine.slope_of_X_ne hx]
  field_simp [sub_ne_zero.mpr hx]
  ring

lemma shortCurve_addX_eq_formula {F : Type*} [Field F] [DecidableEq F]
    (a b x0 x1 y0 y1 : F) (hx : x0 ≠ x1) :
    Affine.addX (shortCurveGen F a b) x0 x1
        (Affine.slope (shortCurveGen F a b) x0 x1 y0 y1) =
      ((y1 - y0) / (x1 - x0)) ^ 2 - x0 - x1 := by
  rw [shortCurve_slope_eq a b x0 x1 y0 y1 hx]
  simp [Affine.addX, shortCurveGen]

lemma signed_pair_zero_x_eq {F : Type*} [Field F] [DecidableEq F]
    (a b x0 y0 x1 y1 : F)
    (h0 : Affine.Nonsingular (shortCurveGen F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurveGen F a b) x1 y1)
    (s0 s1 : Bool)
    (hzero : signedPoint s0 (Affine.Point.some x0 y0 h0) +
      signedPoint s1 (Affine.Point.some x1 y1 h1) = 0) :
    x0 = x1 := by
  obtain ⟨y0', h0', hP0⟩ := signedPoint_some h0 s0
  obtain ⟨y1', h1', hP1⟩ := signedPoint_some h1 s1
  rw [hP0, hP1] at hzero
  have hneg : Affine.Point.some x0 y0' h0' = -Affine.Point.some x1 y1' h1' :=
    eq_neg_of_add_eq_zero_left hzero
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  exact hneg.1

theorem S3eval_factor {F : Type*} [Field F] (a b u v y1 y2 w : F)
    (hP : y1 ^ 2 = u ^ 3 + a * u + b)
    (hQ : y2 ^ 2 = v ^ 3 + a * v + b)
    (hx : u ≠ v) :
    S3eval a b u v w =
      (u - v) ^ 2 *
        (w - (((y2 - y1) / (v - u)) ^ 2 - u - v)) *
        (w - (((-y2 - y1) / (v - u)) ^ 2 - u - v)) := by
  have hcore : ∀ (y2' : F), y2' ^ 2 = v ^ 3 + a * v + b →
      S3eval a b u v w =
        (u - v) ^ 2 *
          (w - (((y2' - y1) / (v - u)) ^ 2 - u - v)) *
          (w - (((-y2' - y1) / (v - u)) ^ 2 - u - v)) := by
    intro y2' hQ'
    set mp := (y2' - y1) / (v - u)
    set mm := (-y2' - y1) / (v - u)
    set xp := mp ^ 2 - u - v
    set xm := mm ^ 2 - u - v
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hvupow : (v - u) ^ 2 ≠ 0 := pow_ne_zero 2 hvu
    have hy1y2 : y1 ^ 2 - y2' ^ 2 = (u - v) * (u ^ 2 + u * v + v ^ 2 + a) := by
      rw [hP, hQ']
      ring
    have hmp_sum : (u - v) ^ 2 * (mp ^ 2 + mm ^ 2) = 2 * (y1 ^ 2 + y2' ^ 2) := by
      dsimp [mp, mm]
      field_simp [hvupow]
      ring
    have hmp_prod : (u - v) * (mp * mm) = u ^ 2 + u * v + v ^ 2 + a := by
      dsimp [mp, mm]
      field_simp [hvu]
      linear_combination (u - v) * hy1y2
    have h1 : (u - v) ^ 2 * (xp + xm) =
        2 * ((u + v) * (u * v + a) + 2 * b) := by
      dsimp [xp, xm]
      have hsum_y : y1 ^ 2 + y2' ^ 2 =
          u ^ 3 + v ^ 3 + a * (u + v) + 2 * b := by
        rw [hP, hQ']; ring
      calc (u - v) ^ 2 * (mp ^ 2 - u - v + (mm ^ 2 - u - v))
          = (u - v) ^ 2 * (mp ^ 2 + mm ^ 2) - 2 * (u - v) ^ 2 * (u + v) := by ring
        _ = 2 * (y1 ^ 2 + y2' ^ 2) - 2 * (u - v) ^ 2 * (u + v) := by rw [hmp_sum]
        _ = 2 * ((u + v) * (u * v + a) + 2 * b) := by rw [hsum_y]; ring
    have h2 : (u - v) ^ 2 * (xp * xm) =
        (u * v - a) ^ 2 - 4 * b * (u + v) := by
      dsimp [xp, xm]
      have hsum_y : y1 ^ 2 + y2' ^ 2 =
          u ^ 3 + v ^ 3 + a * (u + v) + 2 * b := by
        rw [hP, hQ']; ring
      have hsquareprod : (u - v) ^ 2 * (mp ^ 2 * mm ^ 2) =
          (u ^ 2 + u * v + v ^ 2 + a) ^ 2 := by
        have := congrArg (fun z => z ^ 2) hmp_prod
        ring_nf at this ⊢
        exact this
      calc (u - v) ^ 2 * ((mp ^ 2 - u - v) * (mm ^ 2 - u - v))
          = (u - v) ^ 2 * (mp ^ 2 * mm ^ 2) -
              (u + v) * ((u - v) ^ 2 * (mp ^ 2 + mm ^ 2)) +
              (u - v) ^ 2 * (u + v) ^ 2 := by ring
        _ = (u ^ 2 + u * v + v ^ 2 + a) ^ 2 -
              2 * (u + v) * (y1 ^ 2 + y2' ^ 2) +
              (u - v) ^ 2 * (u + v) ^ 2 := by
            rw [hsquareprod, hmp_sum]
            ring
        _ = (u * v - a) ^ 2 - 4 * b * (u + v) := by rw [hsum_y]; ring
    unfold S3eval
    rw [show (u - v) ^ 2 * w ^ 2 -
        2 * ((u + v) * (u * v + a) + 2 * b) * w +
        ((u * v - a) ^ 2 - 4 * b * (u + v)) =
        (u - v) ^ 2 * w ^ 2 - ((u - v) ^ 2 * (xp + xm)) * w +
        ((u - v) ^ 2 * (xp * xm)) by rw [h1, h2]]
    ring
  simpa using hcore y2 hQ

theorem S3eval_eq_zero_of_signed_three_sum {F : Type*} [Field F] [DecidableEq F]
    (a b x0 y0 x1 y1 x2 y2 : F)
    (h0 : Affine.Nonsingular (shortCurveGen F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurveGen F a b) x1 y1)
    (h2ns : Affine.Nonsingular (shortCurveGen F a b) x2 y2)
    (hx01 : x0 ≠ x1) (s0 s1 s2 : Bool)
    (hsum : signedPoint s0 (Affine.Point.some x0 y0 h0) +
      signedPoint s1 (Affine.Point.some x1 y1 h1) +
      signedPoint s2 (Affine.Point.some x2 y2 h2ns) = 0) :
    S3eval a b x0 x1 x2 = 0 := by
  let W := shortCurveGen F a b
  obtain ⟨y0', h0', hP0⟩ := signedPoint_some (W := W) h0 s0
  obtain ⟨y1', h1', hP1⟩ := signedPoint_some (W := W) h1 s1
  obtain ⟨y2', h2', hP2⟩ := signedPoint_some (W := W) h2ns s2
  rw [hP0, hP1, hP2] at hsum
  have hAB : Affine.Point.some x0 y0' h0' + Affine.Point.some x1 y1' h1' =
      -Affine.Point.some x2 y2' h2' :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hsum)
  have hadd := Affine.Point.add_of_X_ne (W := W) hx01
    (x₁ := x0) (y₁ := y0') (h₁ := h0')
    (x₂ := x1) (y₂ := y1') (h₂ := h1')
  have hx_eq : x2 = Affine.addX W x0 x1
      (Affine.slope W x0 x1 y0' y1') := by
    rw [Affine.Point.neg_some] at hAB
    rw [hadd] at hAB
    rw [Affine.Point.some.injEq] at hAB
    exact hAB.1.symm
  have hcurve0 : y0' ^ 2 = x0 ^ 3 + a * x0 + b := by
    have := h0'.1
    rw [Affine.equation_iff] at this
    simpa [W, shortCurveGen] using this
  have hcurve1 : y1' ^ 2 = x1 ^ 3 + a * x1 + b := by
    have := h1'.1
    rw [Affine.equation_iff] at this
    simpa [W, shortCurveGen] using this
  have hx_formula : x2 = ((y1' - y0') / (x1 - x0)) ^ 2 - x0 - x1 := by
    rw [hx_eq]
    exact shortCurve_addX_eq_formula a b x0 x1 y0' y1' hx01
  rw [S3eval_factor a b x0 x1 y0' y1' x2 hcurve0 hcurve1 hx01, hx_formula]
  ring

theorem S4eval_eq_zero_of_signed_four_sum {F : Type*} [Field F] [DecidableEq F]
    (a b x0 y0 x1 y1 x2 y2 x3 y3 : F)
    (h0 : Affine.Nonsingular (shortCurveGen F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurveGen F a b) x1 y1)
    (h2ns : Affine.Nonsingular (shortCurveGen F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurveGen F a b) x3 y3)
    (hx01 : x0 ≠ x1) (hx23 : x2 ≠ x3)
    (s0 s1 s2 s3 : Bool)
    (hsum : signedPoint s0 (Affine.Point.some x0 y0 h0) +
        signedPoint s1 (Affine.Point.some x1 y1 h1) +
        signedPoint s2 (Affine.Point.some x2 y2 h2ns) +
        signedPoint s3 (Affine.Point.some x3 y3 h3) = 0) :
    S4eval a b x0 x1 x2 x3 = 0 := by
  let W := shortCurveGen F a b
  let P0 : Affine.Point W := Affine.Point.some x0 y0 h0
  let P1 : Affine.Point W := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point W := Affine.Point.some x2 y2 h2ns
  let P3 : Affine.Point W := Affine.Point.some x3 y3 h3
  let T : Affine.Point W := signedPoint s0 P0 + signedPoint s1 P1
  have hTne : T ≠ 0 := by
    intro hT0
    have hpair : signedPoint s0 P0 + signedPoint s1 P1 = 0 := by
      simpa [T] using hT0
    exact hx01 (signed_pair_zero_x_eq a b x0 y0 x1 y1 h0 h1 s0 s1 hpair)
  cases hTcase : T with
  | zero => exact absurd hTcase hTne
  | some xT yT hTns =>
      have hQ : T = Affine.Point.some xT yT hTns := hTcase
      have hE0 : signedPoint s0 P0 + signedPoint s1 P1 +
          signedPoint false (Affine.Point.some xT yT hTns) = 0 := by
        have hnegQ : -(Affine.Point.some xT yT hTns) =
            signedPoint false (Affine.Point.some xT yT hTns) := by
          simp [signedPoint]
        rw [← hnegQ, ← hQ]
        change T + (-T) = 0
        exact add_neg_cancel T
      have hsumT : T + signedPoint s2 P2 + signedPoint s3 P3 = 0 := by
        simpa [T, P0, P1, P2, P3, add_assoc] using hsum
      have hE1 : signedPoint s2 P2 + signedPoint s3 P3 +
          signedPoint true (Affine.Point.some xT yT hTns) = 0 := by
        have h := hsumT
        rw [hQ] at h
        simp only [signedPoint_true]
        simpa [add_assoc, add_comm, add_left_comm] using h
      have hS3a : S3eval a b x0 x1 xT = 0 :=
        S3eval_eq_zero_of_signed_three_sum a b x0 y0 x1 y1 xT yT
          h0 h1 hTns hx01 s0 s1 false hE0
      have hS3b : S3eval a b x2 x3 xT = 0 :=
        S3eval_eq_zero_of_signed_three_sum a b x2 y2 x3 y3 xT yT
          h2ns h3 hTns hx23 s2 s3 true hE1
      exact S4eval_eq_zero_of_S3eval_common_root a b x0 x1 x2 x3 xT hS3a hS3b

theorem S5evalFixed_eq_zero_of_signed_five_sum {F : Type*} [Field F] [DecidableEq F]
    (a b x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : F)
    (h0 : Affine.Nonsingular (shortCurveGen F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurveGen F a b) x1 y1)
    (h2ns : Affine.Nonsingular (shortCurveGen F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurveGen F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurveGen F a b) x4 y4)
    (hx01 : x0 ≠ x1) (hx34 : x3 ≠ x4)
    (s0 s1 s2 s3 s4 : Bool)
    (hx2X : x2 ≠ affineX (signedPoint s3
      (Affine.Point.some x3 y3 h3) + signedPoint s4
      (Affine.Point.some x4 y4 h4)))
    (hsum : signedPoint s0 (Affine.Point.some x0 y0 h0) +
        signedPoint s1 (Affine.Point.some x1 y1 h1) +
        signedPoint s2 (Affine.Point.some x2 y2 h2ns) +
        signedPoint s3 (Affine.Point.some x3 y3 h3) +
        signedPoint s4 (Affine.Point.some x4 y4 h4) = 0) :
    S5evalFixed a b x0 x1 x2 x3 x4 = 0 := by
  let W := shortCurveGen F a b
  let P0 : Affine.Point W := Affine.Point.some x0 y0 h0
  let P1 : Affine.Point W := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point W := Affine.Point.some x2 y2 h2ns
  let P3 : Affine.Point W := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point W := Affine.Point.some x4 y4 h4
  let T : Affine.Point W := signedPoint s3 P3 + signedPoint s4 P4
  have hTne : T ≠ 0 := by
    intro hT0
    have hpair : signedPoint s3 P3 + signedPoint s4 P4 = 0 := by
      simpa [T] using hT0
    exact hx34 (signed_pair_zero_x_eq a b x3 y3 x4 y4 h3 h4 s3 s4 hpair)
  cases hTcase : T with
  | zero => exact absurd hTcase hTne
  | some xT yT hTns =>
      have hQ : T = Affine.Point.some xT yT hTns := hTcase
      have hpairX : affineX (signedPoint s3 (Affine.Point.some x3 y3 h3) +
          signedPoint s4 (Affine.Point.some x4 y4 h4)) = xT := by
        have hT_def : signedPoint s3 (Affine.Point.some x3 y3 h3) +
            signedPoint s4 (Affine.Point.some x4 y4 h4) = T := rfl
        rw [hT_def, hQ]
        simp [affineX]
      have hx2T : x2 ≠ xT := fun hx => hx2X (hx.trans hpairX.symm)
      have hE3 : signedPoint s3 P3 + signedPoint s4 P4 +
          signedPoint false (Affine.Point.some xT yT hTns) = 0 := by
        have hnegQ : -(Affine.Point.some xT yT hTns) =
            signedPoint false (Affine.Point.some xT yT hTns) := by
          simp [signedPoint]
        rw [← hnegQ, ← hQ]
        change T + (-T) = 0
        exact add_neg_cancel T
      have hsumT : signedPoint s0 P0 + signedPoint s1 P1 + signedPoint s2 P2 +
          signedPoint true (Affine.Point.some xT yT hTns) = 0 := by
        have h := hsum
        have hpairQ : signedPoint s3 P3 + signedPoint s4 P4 =
            Affine.Point.some xT yT hTns := by simpa [T] using hQ
        have h' : signedPoint s0 P0 + signedPoint s1 P1 + signedPoint s2 P2 +
            (signedPoint s3 P3 + signedPoint s4 P4) = 0 := by
          simpa [P0, P1, P2, P3, P4, add_assoc] using h
        rw [hpairQ] at h'
        simpa [signedPoint, add_assoc] using h'
      have hS3 : S3eval a b x3 x4 xT = 0 :=
        S3eval_eq_zero_of_signed_three_sum a b x3 y3 x4 y4 xT yT
          h3 h4 hTns hx34 s3 s4 false hE3
      have hS4 : S4eval a b x0 x1 x2 xT = 0 :=
        S4eval_eq_zero_of_signed_four_sum a b x0 y0 x1 y1 x2 y2 xT yT
          h0 h1 h2ns hTns hx01 hx2T s0 s1 s2 true (by
            simpa [signedPoint, P0, P1, P2] using hsumT)
      exact S5evalFixed_eq_zero_of_common_root a b x0 x1 x2 x3 x4 xT hS4 hS3

theorem S6evalFixed_eq_zero_of_signed_six_sum {F : Type*} [Field F] [DecidableEq F]
    (a b x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : F)
    (h0 : Affine.Nonsingular (shortCurveGen F a b) x0 y0)
    (h1 : Affine.Nonsingular (shortCurveGen F a b) x1 y1)
    (h2ns : Affine.Nonsingular (shortCurveGen F a b) x2 y2)
    (h3 : Affine.Nonsingular (shortCurveGen F a b) x3 y3)
    (h4 : Affine.Nonsingular (shortCurveGen F a b) x4 y4)
    (h5 : Affine.Nonsingular (shortCurveGen F a b) x5 y5)
    (hx01 : x0 ≠ x1) (hx45 : x4 ≠ x5)
    (s0 s1 s2 s3 s4 s5 : Bool)
    (hx3X : x3 ≠ affineX (signedPoint s4
      (Affine.Point.some x4 y4 h4) + signedPoint s5
      (Affine.Point.some x5 y5 h5)))
    (hx2Y : x2 ≠ affineX (signedPoint s3
      (Affine.Point.some x3 y3 h3) + signedPoint true
      (signedPoint s4 (Affine.Point.some x4 y4 h4) +
        signedPoint s5 (Affine.Point.some x5 y5 h5))))
    (hsum : signedPoint s0 (Affine.Point.some x0 y0 h0) +
        signedPoint s1 (Affine.Point.some x1 y1 h1) +
        signedPoint s2 (Affine.Point.some x2 y2 h2ns) +
        signedPoint s3 (Affine.Point.some x3 y3 h3) +
        signedPoint s4 (Affine.Point.some x4 y4 h4) +
        signedPoint s5 (Affine.Point.some x5 y5 h5) = 0) :
    S6evalFixed a b x0 x1 x2 x3 x4 x5 = 0 := by
  let W := shortCurveGen F a b
  let P0 : Affine.Point W := Affine.Point.some x0 y0 h0
  let P1 : Affine.Point W := Affine.Point.some x1 y1 h1
  let P2 : Affine.Point W := Affine.Point.some x2 y2 h2ns
  let P3 : Affine.Point W := Affine.Point.some x3 y3 h3
  let P4 : Affine.Point W := Affine.Point.some x4 y4 h4
  let P5 : Affine.Point W := Affine.Point.some x5 y5 h5
  let T : Affine.Point W := signedPoint s4 P4 + signedPoint s5 P5
  have hTne : T ≠ 0 := by
    intro hT0
    have hpair : signedPoint s4 P4 + signedPoint s5 P5 = 0 := by
      simpa [T] using hT0
    exact hx45 (signed_pair_zero_x_eq a b x4 y4 x5 y5 h4 h5 s4 s5 hpair)
  cases hTcase : T with
  | zero => exact absurd hTcase hTne
  | some xT yT hTns =>
      have hQ : T = Affine.Point.some xT yT hTns := hTcase
      have hpairX : affineX (signedPoint s4 (Affine.Point.some x4 y4 h4) +
          signedPoint s5 (Affine.Point.some x5 y5 h5)) = xT := by
        have hT_def : signedPoint s4 (Affine.Point.some x4 y4 h4) +
            signedPoint s5 (Affine.Point.some x5 y5 h5) = T := rfl
        rw [hT_def, hQ]
        simp [affineX]
      have hx3T : x3 ≠ xT := fun hx => hx3X (hx.trans hpairX.symm)
      have hE4 : signedPoint s4 P4 + signedPoint s5 P5 +
          signedPoint false (Affine.Point.some xT yT hTns) = 0 := by
        have hnegQ : -(Affine.Point.some xT yT hTns) =
            signedPoint false (Affine.Point.some xT yT hTns) := by
          simp [signedPoint]
        rw [← hnegQ, ← hQ]
        change T + (-T) = 0
        exact add_neg_cancel T
      have hS3 : S3eval a b x4 x5 xT = 0 :=
        S3eval_eq_zero_of_signed_three_sum a b x4 y4 x5 y5 xT yT
          h4 h5 hTns hx45 s4 s5 false hE4
      have hpairQ : signedPoint s4 P4 + signedPoint s5 P5 =
          Affine.Point.some xT yT hTns := by simpa [T] using hQ
      have hsumT : signedPoint s0 P0 + signedPoint s1 P1 + signedPoint s2 P2 +
          signedPoint s3 P3 + signedPoint true (Affine.Point.some xT yT hTns) = 0 := by
        have h := hsum
        have h' : signedPoint s0 P0 + signedPoint s1 P1 + signedPoint s2 P2 +
            signedPoint s3 P3 + (signedPoint s4 P4 + signedPoint s5 P5) = 0 := by
          simpa [P0, P1, P2, P3, P4, P5, add_assoc] using h
        rw [hpairQ] at h'
        simpa [signedPoint, add_assoc] using h'
      have hx2Y' : x2 ≠ affineX (signedPoint s3 P3 +
          signedPoint true (Affine.Point.some xT yT hTns)) := by
        have hpairpoint : affineX (signedPoint s3 (Affine.Point.some x3 y3 h3) +
            signedPoint true (Affine.Point.some xT yT hTns)) =
            affineX (signedPoint s3 P3 + signedPoint true T) := by
          rw [hQ]
        have hpairT : affineX (signedPoint s3 P3 + signedPoint true T) =
            affineX (signedPoint s3 (Affine.Point.some x3 y3 h3) +
              signedPoint true (signedPoint s4 (Affine.Point.some x4 y4 h4) +
                signedPoint s5 (Affine.Point.some x5 y5 h5))) := by
          simp [T, P3, P4, P5]
        have hside : affineX (signedPoint s3 P3 +
            signedPoint true (Affine.Point.some xT yT hTns)) =
            affineX (signedPoint s3 (Affine.Point.some x3 y3 h3) +
              signedPoint true (signedPoint s4 (Affine.Point.some x4 y4 h4) +
                signedPoint s5 (Affine.Point.some x5 y5 h5))) := by
          rw [← hpairpoint, ← hQ, hpairT]
        intro hx
        exact hx2Y (hx.trans hside)
      have hS5 : S5evalFixed a b x0 x1 x2 x3 xT = 0 :=
        S5evalFixed_eq_zero_of_signed_five_sum a b x0 y0 x1 y1 x2 y2 x3 y3
          xT yT h0 h1 h2ns h3 hTns hx01 hx3T s0 s1 s2 s3 true hx2Y' (by
            simpa [signedPoint, P0, P1, P2, P3] using hsumT)
      have hSpoly : (S5polyFixed a b x0 x1 x2 x3).eval xT = 0 := by
        simpa [eval_S5polyFixed] using hS5
      have hS3poly : S3poly a b x4 x5 ≠ 0 := by
        intro hzero
        have hcoeff : (S3poly a b x4 x5).coeff 2 = (x4 - x5) ^ 2 := by
          rw [S3poly_eq_formula]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_X]
          norm_num
        rw [hzero] at hcoeff
        exact pow_ne_zero 2 (sub_ne_zero.mpr hx45) hcoeff.symm
      exact S6evalFixed_eq_zero_of_common_root a b x0 x1 x2 x3 x4 x5 xT
        (Or.inr hS3poly) hSpoly (by simpa using hS3)

noncomputable def semaevSignedRelationFactor {F : Type*} [Field F] [DecidableEq F]
    [Fintype F] (a b : F) (n : ℕ) :
    Unit → ((Fin n → F) × (Fin n → F) × (Fin n → Bool)) → Bool := by
  classical
  exact fun _ d =>
    let W := shortCurveGen F a b
    let pt : Fin n → Affine.Point W := fun i =>
      if h : Affine.Nonsingular W (d.1 i) (d.2.1 i) then
        Affine.Point.some (d.1 i) (d.2.1 i) h
      else 0
    decide ((∀ i, Affine.Nonsingular W (d.1 i) (d.2.1 i)) ∧
      ∑ i : Fin n, signedPoint (d.2.2 i) (pt i) = 0)

theorem signedRelationWitness_data
    {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    (a b : F) (n : ℕ)
    (w : BoolNetworkWitness (semaevSignedRelationFactor a b n)) :
    ∃ (hns : ∀ i, Affine.Nonsingular (shortCurveGen F a b)
        ((w.assignment).1 i) ((w.assignment).2.1 i)),
      ∑ i : Fin n, signedPoint ((w.assignment).2.2 i)
        (Affine.Point.some ((w.assignment).1 i) ((w.assignment).2.1 i) (hns i)) = 0 := by
  classical
  have hsat := w.verified ()
  have hprop : (∀ i, Affine.Nonsingular (shortCurveGen F a b)
        ((w.assignment).1 i) ((w.assignment).2.1 i)) ∧
      ∑ i : Fin n, signedPoint ((w.assignment).2.2 i)
        ((if h : Affine.Nonsingular (shortCurveGen F a b)
            ((w.assignment).1 i) ((w.assignment).2.1 i) then
          Affine.Point.some ((w.assignment).1 i) ((w.assignment).2.1 i) h else 0)) = 0 := by
    simpa [semaevSignedRelationFactor] using hsat
  have hns := hprop.1
  refine ⟨hns, ?_⟩
  have hpt : ∀ i, (if h : Affine.Nonsingular (shortCurveGen F a b)
      ((w.assignment).1 i) ((w.assignment).2.1 i) then
      Affine.Point.some ((w.assignment).1 i) ((w.assignment).2.1 i) h else 0) =
      Affine.Point.some ((w.assignment).1 i) ((w.assignment).2.1 i) (hns i) := by
    intro i
    simp [hns i]
  simpa [hpt] using hprop.2

theorem S3eval_eq_zero_of_signedRelation_data
    {F : Type*} [Field F] [DecidableEq F]
    (a b : F) (xs ys : Fin 3 → F) (ss : Fin 3 → Bool)
    (hns : ∀ i, Affine.Nonsingular (shortCurveGen F a b) (xs i) (ys i))
    (hsum : ∑ i : Fin 3, signedPoint (ss i)
      (Affine.Point.some (xs i) (ys i) (hns i)) = 0)
    (hx01 : xs 0 ≠ xs 1) :
    S3eval a b (xs 0) (xs 1) (xs 2) = 0 := by
  have hsum' : signedPoint (ss 0) (Affine.Point.some (xs 0) (ys 0) (hns 0)) +
      signedPoint (ss 1) (Affine.Point.some (xs 1) (ys 1) (hns 1)) +
      signedPoint (ss 2) (Affine.Point.some (xs 2) (ys 2) (hns 2)) = 0 := by
    simpa [Fin.sum_univ_three] using hsum
  exact S3eval_eq_zero_of_signed_three_sum a b (xs 0) (ys 0) (xs 1) (ys 1)
    (xs 2) (ys 2) (hns 0) (hns 1) (hns 2) hx01 (ss 0) (ss 1) (ss 2) hsum'

theorem S4eval_eq_zero_of_signedRelation_data
    {F : Type*} [Field F] [DecidableEq F]
    (a b : F) (xs ys : Fin 4 → F) (ss : Fin 4 → Bool)
    (hns : ∀ i, Affine.Nonsingular (shortCurveGen F a b) (xs i) (ys i))
    (hsum : ∑ i : Fin 4, signedPoint (ss i)
      (Affine.Point.some (xs i) (ys i) (hns i)) = 0)
    (hx01 : xs 0 ≠ xs 1) (hx23 : xs 2 ≠ xs 3) :
    S4eval a b (xs 0) (xs 1) (xs 2) (xs 3) = 0 := by
  have hsum' : signedPoint (ss 0) (Affine.Point.some (xs 0) (ys 0) (hns 0)) +
      signedPoint (ss 1) (Affine.Point.some (xs 1) (ys 1) (hns 1)) +
      signedPoint (ss 2) (Affine.Point.some (xs 2) (ys 2) (hns 2)) +
      signedPoint (ss 3) (Affine.Point.some (xs 3) (ys 3) (hns 3)) = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  exact S4eval_eq_zero_of_signed_four_sum a b (xs 0) (ys 0) (xs 1) (ys 1)
    (xs 2) (ys 2) (xs 3) (ys 3) (hns 0) (hns 1) (hns 2) (hns 3)
    hx01 hx23 (ss 0) (ss 1) (ss 2) (ss 3) hsum'

theorem S5evalFixed_eq_zero_of_signedRelation_data
    {F : Type*} [Field F] [DecidableEq F]
    (a b : F) (xs ys : Fin 5 → F) (ss : Fin 5 → Bool)
    (hns : ∀ i, Affine.Nonsingular (shortCurveGen F a b) (xs i) (ys i))
    (hsum : ∑ i : Fin 5, signedPoint (ss i)
      (Affine.Point.some (xs i) (ys i) (hns i)) = 0)
    (hx01 : xs 0 ≠ xs 1) (hx34 : xs 3 ≠ xs 4)
    (hx2X : xs 2 ≠ affineX (signedPoint (ss 3)
      (Affine.Point.some (xs 3) (ys 3) (hns 3)) + signedPoint (ss 4)
      (Affine.Point.some (xs 4) (ys 4) (hns 4)))) :
    S5evalFixed a b (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) = 0 := by
  have hsum' : signedPoint (ss 0) (Affine.Point.some (xs 0) (ys 0) (hns 0)) +
      signedPoint (ss 1) (Affine.Point.some (xs 1) (ys 1) (hns 1)) +
      signedPoint (ss 2) (Affine.Point.some (xs 2) (ys 2) (hns 2)) +
      signedPoint (ss 3) (Affine.Point.some (xs 3) (ys 3) (hns 3)) +
      signedPoint (ss 4) (Affine.Point.some (xs 4) (ys 4) (hns 4)) = 0 := by
    simpa [Fin.sum_univ_five] using hsum
  exact S5evalFixed_eq_zero_of_signed_five_sum a b
    (xs 0) (ys 0) (xs 1) (ys 1) (xs 2) (ys 2) (xs 3) (ys 3) (xs 4) (ys 4)
    (hns 0) (hns 1) (hns 2) (hns 3) (hns 4) hx01 hx34
    (ss 0) (ss 1) (ss 2) (ss 3) (ss 4) hx2X hsum'

theorem S6evalFixed_eq_zero_of_signedRelation_data
    {F : Type*} [Field F] [DecidableEq F]
    (a b : F) (xs ys : Fin 6 → F) (ss : Fin 6 → Bool)
    (hns : ∀ i, Affine.Nonsingular (shortCurveGen F a b) (xs i) (ys i))
    (hsum : ∑ i : Fin 6, signedPoint (ss i)
      (Affine.Point.some (xs i) (ys i) (hns i)) = 0)
    (hx01 : xs 0 ≠ xs 1) (hx45 : xs 4 ≠ xs 5)
    (hx3X : xs 3 ≠ affineX (signedPoint (ss 4)
      (Affine.Point.some (xs 4) (ys 4) (hns 4)) + signedPoint (ss 5)
      (Affine.Point.some (xs 5) (ys 5) (hns 5))))
    (hx2Y : xs 2 ≠ affineX (signedPoint (ss 3)
      (Affine.Point.some (xs 3) (ys 3) (hns 3)) + signedPoint true
      (signedPoint (ss 4) (Affine.Point.some (xs 4) (ys 4) (hns 4)) +
        signedPoint (ss 5) (Affine.Point.some (xs 5) (ys 5) (hns 5))))) :
    S6evalFixed a b (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) = 0 := by
  have hsum' : signedPoint (ss 0) (Affine.Point.some (xs 0) (ys 0) (hns 0)) +
      signedPoint (ss 1) (Affine.Point.some (xs 1) (ys 1) (hns 1)) +
      signedPoint (ss 2) (Affine.Point.some (xs 2) (ys 2) (hns 2)) +
      signedPoint (ss 3) (Affine.Point.some (xs 3) (ys 3) (hns 3)) +
      signedPoint (ss 4) (Affine.Point.some (xs 4) (ys 4) (hns 4)) +
      signedPoint (ss 5) (Affine.Point.some (xs 5) (ys 5) (hns 5)) = 0 := by
    simpa [Fin.sum_univ_six] using hsum
  exact S6evalFixed_eq_zero_of_signed_six_sum a b
    (xs 0) (ys 0) (xs 1) (ys 1) (xs 2) (ys 2) (xs 3) (ys 3) (xs 4) (ys 4)
    (xs 5) (ys 5) (hns 0) (hns 1) (hns 2) (hns 3) (hns 4) (hns 5)
    hx01 hx45 (ss 0) (ss 1) (ss 2) (ss 3) (ss 4) (ss 5) hx3X hx2Y hsum'
end SemaevTensorBarrier
