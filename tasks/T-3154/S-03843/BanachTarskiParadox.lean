import Mathlib

/-!
# The Hausdorff Paradox (1914) & Banach–Tarski Paradox (1924) on `S²` and `B³`
100%-from-scratch Lean 4 + Mathlib formalization: `SO(3)` / `Isom(ℝ³)` actions, 3-vector
rigidity, explicit free rank-2 subgroup `⟨rotA, rotB⟩ ≤ SO(3)` via rational `3/5, 4/5`
rotations and `ZMod 5` tracking, Hausdorff Paradox on `S² \ D`, countable absorption on `S²`,
Banach–Tarski Paradox on `S²` and solid unit ball `B³`, and total invariant measure impossibility.
-/

namespace BanachTarskiParadox

abbrev Vec3 := Fin 3 → ℝ

def dot3 (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def normSq (v : Vec3) : ℝ := dot3 v v
def cross3 (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
def S2 : Set Vec3 := {v | normSq v = 1}
def B3 : Set Vec3 := {v | normSq v ≤ 1}
def B3Punct : Set Vec3 := B3 \ {0}

lemma dot3_eq_dotProduct (u v : Vec3) : dot3 u v = dotProduct u v := by
  simp [dot3, dotProduct, Fin.sum_univ_three]

lemma normSq_nonneg (v : Vec3) : 0 ≤ normSq v := by
  unfold normSq dot3; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma normSq_eq_zero_iff (v : Vec3) : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h; unfold normSq dot3 at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    ext i; fin_cases i <;> assumption
  · rintro rfl; simp [normSq, dot3]

lemma normSq_smul (c : ℝ) (v : Vec3) : normSq (c • v) = c ^ 2 * normSq v := by
  simp [normSq, dot3]; ring

lemma normSq_cross3 (u v : Vec3) : normSq (cross3 u v) = normSq u * normSq v - (dot3 u v) ^ 2 := by
  simp [normSq, dot3, cross3]; ring

lemma normSq_add_le (u v : Vec3) : normSq (u + v) ≤ 2 * normSq u + 2 * normSq v := by
  unfold normSq dot3; simp only [Pi.add_apply]
  nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]

@[ext]
structure SO3 where
  mat : Matrix (Fin 3) (Fin 3) ℝ
  orth : mat.transpose * mat = 1
  det_one : mat.det = 1

namespace SO3

lemma orth_right (R : SO3) : R.mat * R.mat.transpose = 1 := by
  have hinv : R.mat * R.mat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R.mat (by rw [R.det_one]; exact isUnit_one)
  have heq : R.mat.transpose = R.mat⁻¹ := by
    calc R.mat.transpose = R.mat.transpose * (R.mat * R.mat⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (R.mat.transpose * R.mat) * R.mat⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = R.mat⁻¹ := by rw [R.orth, Matrix.one_mul]
  rw [heq, hinv]

instance : Group SO3 where
  one := ⟨1, by simp, by simp⟩
  mul A B := ⟨A.mat * B.mat, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.mat.transpose,
        A.orth, Matrix.one_mul, B.orth], by rw [Matrix.det_mul, A.det_one, B.det_one, mul_one]⟩
  inv A := ⟨A.mat.transpose, by rw [Matrix.transpose_transpose]; exact A.orth_right,
    by rw [Matrix.det_transpose]; exact A.det_one⟩
  mul_assoc A B C := SO3.ext (Matrix.mul_assoc A.mat B.mat C.mat)
  one_mul A := SO3.ext (Matrix.one_mul A.mat)
  mul_one A := SO3.ext (Matrix.mul_one A.mat)
  inv_mul_cancel A := SO3.ext A.orth

@[simp] lemma one_mat : (1 : SO3).mat = 1 := rfl
@[simp] lemma mul_mat (A B : SO3) : (A * B).mat = A.mat * B.mat := rfl
@[simp] lemma inv_mat (A : SO3) : (A⁻¹).mat = A.mat.transpose := rfl

instance : MulAction SO3 Vec3 where
  smul R v := R.mat.mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul A B v := (Matrix.mulVec_mulVec v A.mat B.mat).symm

lemma smul_def (R : SO3) (v : Vec3) : R • v = R.mat.mulVec v := rfl
lemma smul_add (R : SO3) (u v : Vec3) : R • (u + v) = R • u + R • v := Matrix.mulVec_add R.mat u v
lemma smul_sub (R : SO3) (u v : Vec3) : R • (u - v) = R • u - R • v := Matrix.mulVec_sub R.mat u v
lemma smul_neg (R : SO3) (v : Vec3) : R • (-v) = -(R • v) := by
  ext i; simp [smul_def, Matrix.mulVec, dotProduct]
lemma smul_zero (R : SO3) : R • (0 : Vec3) = 0 := Matrix.mulVec_zero R.mat
lemma smul_smul_real (R : SO3) (c : ℝ) (v : Vec3) : R • (c • v) = c • (R • v) := Matrix.mulVec_smul R.mat c v

lemma dot3_smul (R : SO3) (u v : Vec3) : dot3 (R • u) (R • v) = dot3 u v := by
  rw [dot3_eq_dotProduct, dot3_eq_dotProduct, smul_def, smul_def, Matrix.dotProduct_mulVec]
  have hvt : Matrix.vecMul (R.mat.mulVec u) R.mat = R.mat.transpose.mulVec (R.mat.mulVec u) := by
    ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hvt, Matrix.mulVec_mulVec, R.orth, Matrix.one_mulVec]

lemma normSq_smul_SO3 (R : SO3) (v : Vec3) : normSq (R • v) = normSq v := R.dot3_smul v v
lemma mem_S2_smul (R : SO3) (v : Vec3) : R • v ∈ S2 ↔ v ∈ S2 := by simp [S2, normSq_smul_SO3]
lemma mem_B3_smul (R : SO3) (v : Vec3) : R • v ∈ B3 ↔ v ∈ B3 := by simp [B3, normSq_smul_SO3]

lemma cross3_smul (R : SO3) (u v : Vec3) : R • cross3 u v = cross3 (R • u) (R • v) := by
  have hcof : R.mat.transpose.mulVec (cross3 (R.mat.mulVec u) (R.mat.mulVec v)) =
      R.mat.det • cross3 u v := by
    ext i; fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross3, Matrix.det_fin_three]; ring
  have h1 := congrArg R.mat.mulVec hcof
  rw [Matrix.mulVec_mulVec, R.orth_right, Matrix.one_mulVec, R.det_one, one_smul] at h1
  exact h1.symm

theorem eq_one_of_fixes_two_noncollinear (R : SO3) {u v : Vec3}
    (hu : u ∈ S2) (hv : v ∈ S2) (huv : v ≠ u) (huv_neg : v ≠ -u)
    (hRu : R • u = u) (hRv : R • v = v) : R = 1 := by
  let w : Vec3 := cross3 u v
  have hRw : R • w = w := by dsimp only [w]; rw [R.cross3_smul, hRu, hRv]
  have hw_pos : 0 < normSq w := by
    rw [normSq_cross3]
    have hu1 : normSq u = 1 := hu; have hv1 : normSq v = 1 := hv
    rw [hu1, hv1, mul_one]
    have hnn : 0 ≤ 1 - (dot3 u v) ^ 2 := by
      have := normSq_nonneg (cross3 u v); rw [normSq_cross3, hu1, hv1, mul_one] at this; exact this
    by_contra hle; push Not at hle
    rcases sq_eq_one_iff.mp (by linarith : (dot3 u v) ^ 2 = 1) with h1 | hm1
    · have hsub0 : normSq (v - u) = 0 := by
        have : normSq (v - u) = normSq v - 2 * dot3 u v + normSq u := by simp [normSq, dot3]; ring
        rw [this, hu1, hv1, h1]; ring
      exact huv (sub_eq_zero.mp ((normSq_eq_zero_iff (v - u)).mp hsub0))
    · have hadd0 : normSq (v + u) = 0 := by
        have : normSq (v + u) = normSq v + 2 * dot3 u v + normSq u := by simp [normSq, dot3]; ring
        rw [this, hu1, hv1, hm1]; ring
      exact huv_neg (eq_neg_of_add_eq_zero_left ((normSq_eq_zero_iff (v + u)).mp hadd0))
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![u, v, w]).transpose
  have hQ_det : Q.det = normSq w := by
    rw [Matrix.det_transpose, Matrix.det_fin_three]
    simp [Q, w, normSq, dot3, cross3]; ring
  have hRQ : R.mat * Q = Q := by
    ext i j
    have hcol : (R.mat * Q) i j = (R • (fun r => Q r j)) i := by
      simp [Matrix.mul_apply, smul_def, Matrix.mulVec, dotProduct]
    rw [hcol]; fin_cases j
    · change (R • u) i = u i; rw [hRu]
    · change (R • v) i = v i; rw [hRv]
    · change (R • w) i = w i; rw [hRw]
  have hinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr (hQ_det ▸ ne_of_gt hw_pos))
  exact SO3.ext (by calc R.mat = R.mat * (Q * Q⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = (R.mat * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = Q * Q⁻¹ := by rw [hRQ]
    _ = 1 := hinv)

lemma fixedPoints_S2_countable (R : SO3) (hR : R ≠ 1) : Set.Countable {v ∈ S2 | R • v = v} := by
  by_cases hemp : ({v ∈ S2 | R • v = v} : Set Vec3) = ∅
  · rw [hemp]; exact Set.countable_empty
  · obtain ⟨u, huS, hRu⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hsub : {v ∈ S2 | R • v = v} ⊆ ({u, -u} : Set Vec3) := fun v ⟨hvS, hRv⟩ => by
      by_contra hnot; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hR (R.eq_one_of_fixes_two_noncollinear huS hvS hnot.1 hnot.2 hRu hRv)
    exact ((Set.finite_singleton (-u)).insert u).countable.mono hsub

end SO3

@[ext]
structure Isom3 where
  rot : SO3
  trans : Vec3

namespace Isom3

instance : Group Isom3 where
  one := ⟨1, 0⟩
  mul g h := ⟨g.rot * h.rot, g.rot • h.trans + g.trans⟩
  inv g := ⟨g.rot⁻¹, -(g.rot⁻¹ • g.trans)⟩
  mul_assoc a b c := Isom3.ext (mul_assoc a.rot b.rot c.rot) (by
    change (a.rot * b.rot) • c.trans + (a.rot • b.trans + a.trans) =
      a.rot • (b.rot • c.trans + b.trans) + a.trans
    rw [mul_smul, SO3.smul_add, add_assoc])
  one_mul g := Isom3.ext (one_mul g.rot) (by
    change (1 : SO3) • g.trans + 0 = g.trans; rw [one_smul, add_zero])
  mul_one g := Isom3.ext (mul_one g.rot) (by
    change g.rot • (0 : Vec3) + g.trans = g.trans; rw [SO3.smul_zero, zero_add])
  inv_mul_cancel g := Isom3.ext (inv_mul_cancel g.rot) (by
    change g.rot⁻¹ • g.trans + -(g.rot⁻¹ • g.trans) = 0; exact add_neg_cancel _)

instance : MulAction Isom3 Vec3 where
  smul g v := g.rot • v + g.trans
  one_smul v := by change (1 : SO3) • v + 0 = v; rw [one_smul, add_zero]
  mul_smul g h v := by
    change (g.rot * h.rot) • v + (g.rot • h.trans + g.trans) = g.rot • (h.rot • v + h.trans) + g.trans
    rw [mul_smul, SO3.smul_add, add_assoc]

def ofSO3 : SO3 →* Isom3 where
  toFun R := ⟨R, 0⟩
  map_one' := rfl
  map_mul' A B := Isom3.ext rfl (by change (0 : Vec3) = A • (0 : Vec3) + 0; rw [SO3.smul_zero, add_zero])

lemma ofSO3_smul (R : SO3) (v : Vec3) : ofSO3 R • v = R • v := add_zero _

end Isom3

/-! ## Section 2: Explicit Free Subgroup `F₂ ↪ SO(3)` via Rational `3/5, 4/5` Rotations -/

noncomputable def rotA : SO3 where
  mat := Matrix.of ![![(3 : ℝ) / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]]
  orth := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons]; try norm_num)
  det_one := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons]
    norm_num

noncomputable def rotB : SO3 where
  mat := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 3 / 5, -4 / 5], ![0, 4 / 5, 3 / 5]]
  orth := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons]; try norm_num)
  det_one := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons]
    norm_num

inductive Letter : Type | a | ai | b | bi deriving DecidableEq

def Letter.inv : Letter → Letter | .a => .ai | .ai => .a | .b => .bi | .bi => .b
@[simp] lemma Letter.inv_inv (l : Letter) : l.inv.inv = l := by cases l <;> rfl

def IsReduced : List Letter → Prop
  | [] => True | [_] => True | l₁ :: l₂ :: rest => l₁ ≠ l₂.inv ∧ IsReduced (l₂ :: rest)

def pushReduce (l : Letter) : List Letter → List Letter
  | [] => [l] | h :: t => if l = h.inv then t else l :: h :: t

def reduceWord : List Letter → List Letter | [] => [] | l :: r => pushReduce l (reduceWord r)

noncomputable def evalLetter : Letter → SO3 | .a => rotA | .ai => rotA⁻¹ | .b => rotB | .bi => rotB⁻¹
noncomputable def evalWord : List Letter → SO3 | [] => 1 | l :: r => evalLetter l * evalWord r
def invWord : List Letter → List Letter | [] => [] | l :: r => invWord r ++ [l.inv]

lemma evalLetter_inv (l : Letter) : evalLetter l.inv = (evalLetter l)⁻¹ := by cases l <;> simp [Letter.inv, evalLetter]
lemma evalWord_append (u v : List Letter) : evalWord (u ++ v) = evalWord u * evalWord v := by
  induction u with | nil => simp [evalWord] | cons l r ih => simp [evalWord, ih, mul_assoc]
lemma evalWord_invWord (w : List Letter) : evalWord (invWord w) = (evalWord w)⁻¹ := by
  induction w with | nil => simp [invWord, evalWord] | cons l r ih => simp [invWord, evalWord_append, evalWord, ih, evalLetter_inv, mul_inv_rev]
lemma isReduced_tail {l : Letter} {r : List Letter} (h : IsReduced (l :: r)) : IsReduced r := by
  cases r with | nil => trivial | cons _ _ => exact h.2
lemma isReduced_pushReduce (l : Letter) {w : List Letter} (hw : IsReduced w) : IsReduced (pushReduce l w) := by
  cases w with | nil => trivial | cons h t =>
    dsimp only [pushReduce]; by_cases heq : l = h.inv
    · simp only [heq, ↓reduceIte]; exact isReduced_tail hw
    · simp only [heq, ↓reduceIte]; exact ⟨heq, hw⟩
lemma isReduced_reduceWord (w : List Letter) : IsReduced (reduceWord w) := by
  induction w with | nil => trivial | cons l r ih => exact isReduced_pushReduce l ih
lemma evalWord_pushReduce (l : Letter) (w : List Letter) : evalWord (pushReduce l w) = evalLetter l * evalWord w := by
  cases w with | nil => simp [pushReduce, evalWord] | cons h t =>
    dsimp only [pushReduce]; by_cases heq : l = h.inv
    · simp only [heq, ↓reduceIte, evalWord, evalLetter_inv, ← mul_assoc, inv_mul_cancel, one_mul]
    · simp only [heq, ↓reduceIte, evalWord]
lemma evalWord_reduceWord (w : List Letter) : evalWord (reduceWord w) = evalWord w := by
  induction w with | nil => rfl | cons l r ih => rw [reduceWord, evalWord_pushReduce, ih, evalWord]

def intMat : Letter → Matrix (Fin 3) (Fin 3) ℤ
  | .a  => ![![3, -4, 0], ![4, 3, 0], ![0, 0, 5]]
  | .ai => ![![3, 4, 0], ![-4, 3, 0], ![0, 0, 5]]
  | .b  => ![![5, 0, 0], ![0, 3, -4], ![0, 4, 3]]
  | .bi => ![![5, 0, 0], ![0, 3, 4], ![0, -4, 3]]

def intVec : List Letter → (Fin 3 → ℤ)
  | [] => ![0, 1, 0] | l :: r => (intMat l).mulVec (intVec r)

lemma evalLetter_mat_eq (l : Letter) :
    (evalLetter l).mat = ((1 : ℝ) / 5) • (intMat l).map (Int.cast : ℤ → ℝ) := by
  cases l <;>
    (apply Matrix.ext; intro i j
     simp only [evalLetter, SO3.inv_mat, Matrix.transpose_apply, Matrix.smul_apply,
       Matrix.map_apply, smul_eq_mul]
     fin_cases i <;> fin_cases j <;>
       simp [rotA, rotB, intMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_two, Matrix.head_cons] <;> norm_num)

lemma intVec_cast (w : List Letter) :
    (fun i => (intVec w i : ℝ)) = ((5 : ℝ) ^ w.length) • (evalWord w • (![0, 1, 0] : Vec3)) := by
  induction w with
  | nil => ext i; fin_cases i <;> simp [intVec, evalWord]
  | cons l rest ih =>
    have hstep : (fun i => (intVec (l :: rest) i : ℝ)) =
        ((intMat l).map (Int.cast : ℤ → ℝ)).mulVec (fun i => (intVec rest i : ℝ)) := by
      ext i; simp only [intVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply]; push_cast; rfl
    rw [hstep, ih]
    have hM : ((intMat l).map (Int.cast : ℤ → ℝ)) = (5 : ℝ) • (evalLetter l).mat := by
      rw [evalLetter_mat_eq l, smul_smul]; norm_num
    have hsm : ∀ (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3),
        (c • M).mulVec v = c • M.mulVec v := fun c M v => by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hM, hsm, Matrix.mulVec_smul, smul_smul]
    simp only [List.length_cons, pow_succ', evalWord, mul_smul, SO3.smul_def]

def dirMod5 : Letter → (Fin 3 → ZMod 5)
  | .a => ![1, 3, 0] | .ai => ![1, 2, 0] | .b => ![0, 1, 3] | .bi => ![0, 1, 2]

def stepCoeff : Letter → Letter → ZMod 5
  | .a, .a => 1 | .a, .b => 1 | .a, .bi => 1 | .a, .ai => 0
  | .ai, .ai => 1 | .ai, .b => 4 | .ai, .bi => 4 | .ai, .a => 0
  | .b, .b => 1 | .b, .a => 4 | .b, .ai => 1 | .b, .bi => 0
  | .bi, .bi => 1 | .bi, .a => 4 | .bi, .ai => 1 | .bi, .b => 0

lemma stepCoeff_ne_zero {l₁ l₂ : Letter} (hne : l₁ ≠ l₂.inv) : stepCoeff l₁ l₂ ≠ 0 := by
  cases l₁ <;> cases l₂ <;> first | exact (hne rfl).elim | decide
lemma intMat_mod5_mul_dir (l₁ l₂ : Letter) :
    ((intMat l₁).map (Int.cast : ℤ → ZMod 5)).mulVec (dirMod5 l₂) = stepCoeff l₁ l₂ • dirMod5 l₁ := by
  cases l₁ <;> cases l₂ <;> decide
lemma intMat_mod5_mul_base (l : Letter) :
    ∃ c : ZMod 5, c ≠ 0 ∧ ((intMat l).map (Int.cast : ℤ → ZMod 5)).mulVec (![0, 1, 0] : Fin 3 → ZMod 5) = c • dirMod5 l := by
  cases l with
  | a => exact ⟨1, by decide, by decide⟩ | ai => exact ⟨4, by decide, by decide⟩
  | b => exact ⟨3, by decide, by decide⟩ | bi => exact ⟨3, by decide, by decide⟩
lemma dirMod5_ne_zero (l : Letter) : dirMod5 l ≠ 0 := by cases l <;> decide

lemma intVec_mod5_eq_smul_dir :
    ∀ (l : Letter) (rest : List Letter), IsReduced (l :: rest) →
      ∃ c : ZMod 5, c ≠ 0 ∧ (fun i => (intVec (l :: rest) i : ZMod 5)) = c • dirMod5 l
  | l, [], _ => by
    obtain ⟨c, hc0, hc⟩ := intMat_mod5_mul_base l
    refine ⟨c, hc0, ?_⟩
    have hmap : (fun i => (intVec [l] i : ZMod 5)) =
        ((intMat l).map (Int.cast : ℤ → ZMod 5)).mulVec (![0, 1, 0] : Fin 3 → ZMod 5) := by
      ext i; fin_cases i <;> simp [intVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hmap, hc]
  | l₁, l₂ :: t, hred => by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨c₂, hc₂0, hc₂⟩ := intVec_mod5_eq_smul_dir l₂ t hred.2
    have hstep : (fun i => (intVec (l₁ :: l₂ :: t) i : ZMod 5)) =
        ((intMat l₁).map (Int.cast : ℤ → ZMod 5)).mulVec (fun i => (intVec (l₂ :: t) i : ZMod 5)) := by
      ext i; simp only [intVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply]; push_cast; rfl
    rw [hstep, hc₂, Matrix.mulVec_smul, intMat_mod5_mul_dir l₁ l₂, smul_smul]
    exact ⟨c₂ * stepCoeff l₁ l₂, mul_ne_zero hc₂0 (stepCoeff_ne_zero hred.1), rfl⟩

theorem evalWord_ne_one_of_reduced_cons (l : Letter) (rest : List Letter)
    (hred : IsReduced (l :: rest)) : evalWord (l :: rest) ≠ 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro heq
  obtain ⟨c, hc0, hmod⟩ := intVec_mod5_eq_smul_dir l rest hred
  have hcast := intVec_cast (l :: rest); rw [heq, one_smul] at hcast
  have hzero_mod5 : (fun i => (intVec (l :: rest) i : ZMod 5)) = 0 := by
    ext i
    have hi : (intVec (l :: rest) i : ℝ) = (5 : ℝ) ^ (rest.length + 1) * (![0, 1, 0] : Vec3) i := by
      simpa using congrFun hcast i
    have hdvd : (5 : ℤ) ∣ intVec (l :: rest) i := by
      fin_cases i
      · change (5 : ℤ) ∣ intVec (l :: rest) 0
        have h0 : intVec (l :: rest) 0 = 0 := by exact_mod_cast (by simpa using hi : (intVec (l :: rest) 0 : ℝ) = 0)
        rw [h0]; exact dvd_zero 5
      · change (5 : ℤ) ∣ intVec (l :: rest) 1
        have h1 : ((intVec (l :: rest) 1 : ℤ) : ℝ) = (((5 : ℤ) ^ (rest.length + 1) : ℤ) : ℝ) := by
          push_cast; simpa using hi
        have h1' : intVec (l :: rest) 1 = (5 : ℤ) ^ (rest.length + 1) := Int.cast_injective h1
        rw [h1', pow_succ']; exact dvd_mul_right 5 _
      · change (5 : ℤ) ∣ intVec (l :: rest) 2
        have h2 : intVec (l :: rest) 2 = 0 := by exact_mod_cast (by simpa using hi : (intVec (l :: rest) 2 : ℝ) = 0)
        rw [h2]; exact dvd_zero 5
    obtain ⟨q, hq⟩ := hdvd
    change ((intVec (l :: rest) i : ℤ) : ZMod 5) = 0
    rw [hq]; push_cast; rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]
  rw [hzero_mod5] at hmod
  exact dirMod5_ne_zero l (by simpa [smul_smul, inv_mul_cancel₀ hc0] using congrArg (fun v => c⁻¹ • v) hmod.symm)

lemma isReduced_append_cons {u v : List Letter} {a b : Letter}
    (hu : IsReduced (u ++ [a])) (hv : IsReduced (b :: v)) (hab : a ≠ b.inv) :
    IsReduced ((u ++ [a]) ++ (b :: v)) := by
  induction u with
  | nil => exact ⟨hab, hv⟩
  | cons x xs ih =>
    cases xs with | nil => exact ⟨hu.1, hab, hv⟩ | cons y ys => exact ⟨hu.1, ih hu.2⟩

lemma isReduced_invWord {w : List Letter} (hw : IsReduced w) : IsReduced (invWord w) := by
  induction w with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      change IsReduced ((invWord ys ++ [y.inv]) ++ [x.inv])
      exact isReduced_append_cons (ih hw.2) trivial (by rw [Letter.inv_inv]; intro h; exact hw.1 h.symm)

theorem evalWord_inj_on_reduced {u v : List Letter}
    (hu : IsReduced u) (hv : IsReduced v) (heq : evalWord u = evalWord v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons l t => exact (evalWord_ne_one_of_reduced_cons l t hv heq.symm).elim
  | cons l₁ u' ih =>
    cases v with
    | nil => exact (evalWord_ne_one_of_reduced_cons l₁ u' hu heq).elim
    | cons l₂ v' =>
      have hsame : l₁ = l₂ := by
        by_contra hne
        have hinv_ne : l₁.inv ≠ l₂.inv := fun h => hne (by simpa using congrArg Letter.inv h)
        have hred : IsReduced ((invWord u' ++ [l₁.inv]) ++ (l₂ :: v')) :=
          isReduced_append_cons (isReduced_invWord hu) hv hinv_ne
        have he1 : evalWord ((invWord u' ++ [l₁.inv]) ++ (l₂ :: v')) = 1 := by
          change evalWord (invWord (l₁ :: u') ++ (l₂ :: v')) = 1
          rw [evalWord_append, evalWord_invWord, heq, inv_mul_cancel]
        cases hw : (invWord u' ++ [l₁.inv]) ++ (l₂ :: v') with
        | nil => have := congrArg List.length hw; simp at this
        | cons hd tl => rw [hw] at hred he1; exact evalWord_ne_one_of_reduced_cons hd tl hred he1
      subst hsame; congr 1
      have hmul_eq : evalLetter l₁ * evalWord u' = evalLetter l₁ * evalWord v' := by simpa [evalWord] using heq
      exact ih (isReduced_tail hu) (isReduced_tail hv) (mul_left_cancel hmul_eq)

lemma rotA_pow_ne_one {n : ℕ} (hn : 1 ≤ n) : rotA ^ n ≠ 1 := by
  have hred : ∀ k : ℕ, IsReduced (List.replicate k Letter.a) := fun k => by
    induction k with | zero => trivial | succ m ih => cases m with | zero => trivial | succ _ => exact ⟨by decide, ih⟩
  have heval : ∀ k : ℕ, evalWord (List.replicate k Letter.a) = rotA ^ k := fun k => by
    induction k with | zero => rfl | succ m ih => simp [List.replicate_succ, evalWord, evalLetter, ih, pow_succ']
  cases n with | zero => omega | succ m =>
    rw [← heval (m + 1)]; exact evalWord_ne_one_of_reduced_cons .a _ (hred (m + 1))

/-! ## Section 3: Equidecomposability & Paradoxicality Framework -/

def Equidecomp (G : Type*) [Group G] {X : Type*} [MulAction G X] (A B : Set X) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set X) (g : Fin n → G),
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ i j, i ≠ j → Disjoint ((g i • ·) '' P i) ((g j • ·) '' P j)) ∧
    (⋃ i, P i) = A ∧ (⋃ i, (g i • ·) '' P i) = B

def IsParadoxical (G : Type*) [Group G] {X : Type*} [MulAction G X] (A : Set X) : Prop :=
  ∃ A₁ A₂ : Set X, Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ∧ Equidecomp G A₁ A ∧ Equidecomp G A₂ A

namespace Equidecomp

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

lemma of_two_pieces {P₀ P₁ A B : Set X} {g : G}
    (hdisj : Disjoint P₀ P₁) (hgdisj : Disjoint P₀ ((g • ·) '' P₁))
    (hA : P₀ ∪ P₁ = A) (hB : P₀ ∪ (g • ·) '' P₁ = B) : Equidecomp G A B := by
  refine ⟨2, ![P₀, P₁], ![1, g], ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hij rfl).elim
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa using hgdisj
    · simpa using hgdisj.symm
    · exact (hij rfl).elim
  · have hU : (⋃ i : Fin 2, ![P₀, P₁] i) = P₀ ∪ P₁ := by
      ext x; simp [Fin.exists_fin_two]
    rw [hU]; exact hA
  · have hU : (⋃ i : Fin 2, (![(1 : G), g] i • ·) '' ![P₀, P₁] i) = P₀ ∪ (g • ·) '' P₁ := by
      ext x; simp [Fin.exists_fin_two]
    rw [hU]; exact hB

lemma absorb_orbit {S D E : Set X} {g : G}
    (hDE : D ⊆ E) (hES : E ⊆ S) (hgE : (g • ·) '' E = E \ D) : Equidecomp G S (S \ D) := by
  refine of_two_pieces (P₀ := S \ E) (P₁ := E) (g := g) disjoint_sdiff_self_left
    (by rw [hgE]; exact disjoint_sdiff_self_left.mono_right Set.sdiff_subset)
    (by rw [Set.union_comm]; exact Set.union_sdiff_cancel hES) ?_
  rw [hgE]; ext x; simp only [Set.mem_union, Set.mem_sdiff]
  exact ⟨fun h => h.elim (fun ⟨hs, hne⟩ => ⟨hs, fun hd => hne (hDE hd)⟩) (fun ⟨he, hnd⟩ => ⟨hES he, hnd⟩),
    fun ⟨hs, hnd⟩ => by by_cases he : x ∈ E; exact Or.inr ⟨he, hnd⟩; exact Or.inl ⟨hs, he⟩⟩

lemma symm {A B : Set X} (h : Equidecomp G A B) : Equidecomp G B A := by
  obtain ⟨n, P, g, hP_disj, hgP_disj, hPA, hgPB⟩ := h
  have himg : ∀ k, ((g k)⁻¹ • ·) '' ((g k • ·) '' P k) = P k := fun k => by ext x; simp [Set.mem_image]
  refine ⟨n, fun i => (g i • ·) '' P i, fun i => (g i)⁻¹, hgP_disj,
    fun i j hij => by rw [himg i, himg j]; exact hP_disj i j hij, hgPB, by simp_rw [himg]; exact hPA⟩

lemma trans {A B C : Set X} (h₁ : Equidecomp G A B) (h₂ : Equidecomp G B C) : Equidecomp G A C := by
  obtain ⟨n, P, g, hP_disj, hgP_disj, hPA, hgPB⟩ := h₁
  obtain ⟨m, Q, h, hQ_disj, hhQ_disj, hQB, hhQC⟩ := h₂
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let R : Fin (n * m) → Set X := fun k => P (e.symm k).1 ∩ ((g (e.symm k).1)⁻¹ • ·) '' Q (e.symm k).2
  let gh : Fin (n * m) → G := fun k => h (e.symm k).2 * g (e.symm k).1
  have hR_img : ∀ k, (gh k • ·) '' R k =
      (h (e.symm k).2 • ·) '' ((g (e.symm k).1 • ·) '' P (e.symm k).1 ∩ Q (e.symm k).2) := by
    intro k; set i := (e.symm k).1; set j := (e.symm k).2
    ext z; simp only [R, gh, Set.mem_image, Set.mem_inter_iff]; constructor
    · rintro ⟨x, ⟨hxP, y, hyQ, rfl⟩, rfl⟩
      exact ⟨g i • ((g i)⁻¹ • y), ⟨⟨(g i)⁻¹ • y, hxP, rfl⟩, by simpa using hyQ⟩, (mul_smul (h j) (g i) _).symm⟩
    · rintro ⟨w, ⟨⟨x, hxP, rfl⟩, hgxQ⟩, rfl⟩
      exact ⟨x, ⟨hxP, g i • x, hgxQ, inv_smul_smul (g i) x⟩, mul_smul (h j) (g i) x⟩
  refine ⟨n * m, R, gh, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hne; rw [Set.disjoint_left]; intro x hx1 hx2
    have hpair : e.symm k₁ ≠ e.symm k₂ := fun heq => hne (e.symm.injective heq)
    by_cases hi : (e.symm k₁).1 = (e.symm k₂).1
    · have hj : (e.symm k₁).2 ≠ (e.symm k₂).2 := fun hj => hpair (Prod.ext hi hj)
      obtain ⟨y1, hy1Q, hy1x⟩ := hx1.2; obtain ⟨y2, hy2Q, hy2x⟩ := hx2.2
      have : y1 = y2 := by
        have h1 : g (e.symm k₁).1 • x = y1 := by rw [← hy1x, smul_inv_smul]
        have h2 : g (e.symm k₁).1 • x = y2 := by rw [hi, ← hy2x, smul_inv_smul]
        exact h1.symm.trans h2
      exact Set.disjoint_left.mp (hQ_disj _ _ hj) (this ▸ hy1Q) hy2Q
    · exact Set.disjoint_left.mp (hP_disj _ _ hi) hx1.1 hx2.1
  · intro k₁ k₂ hne; rw [hR_img k₁, hR_img k₂, Set.disjoint_left]
    rintro z ⟨w1, ⟨hw1P, hw1Q⟩, rfl⟩ ⟨w2, ⟨hw2P, hw2Q⟩, hz2eq⟩
    have hpair : e.symm k₁ ≠ e.symm k₂ := fun heq => hne (e.symm.injective heq)
    by_cases hj : (e.symm k₁).2 = (e.symm k₂).2
    · have hi : (e.symm k₁).1 ≠ (e.symm k₂).1 := fun hi => hpair (Prod.ext hi hj)
      have hw_eq : w1 = w2 := by
        have h' : h (e.symm k₁).2 • w1 = h (e.symm k₁).2 • w2 := by rw [← hj] at hz2eq; exact hz2eq.symm
        simpa using congrArg ((h (e.symm k₁).2)⁻¹ • ·) h'
      exact Set.disjoint_left.mp (hgP_disj _ _ hi) (hw_eq ▸ hw1P) hw2P
    · exact Set.disjoint_left.mp (hhQ_disj _ _ hj) ⟨w1, hw1Q, rfl⟩ ⟨w2, hw2Q, hz2eq⟩
  · ext x; simp only [Set.mem_iUnion, R]; constructor
    · rintro ⟨k, hxP, _⟩; rw [← hPA]; exact Set.mem_iUnion.mpr ⟨(e.symm k).1, hxP⟩
    · intro hxA; rw [← hPA] at hxA; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxA
      have hgxB : g i • x ∈ B := by rw [← hgPB]; exact Set.mem_iUnion.mpr ⟨i, x, hxi, rfl⟩
      rw [← hQB] at hgxB; obtain ⟨j, hgxj⟩ := Set.mem_iUnion.mp hgxB
      refine ⟨e (i, j), ?_⟩; simp only [Equiv.symm_apply_apply]; exact ⟨hxi, g i • x, hgxj, by simp⟩
  · ext z; simp only [Set.mem_iUnion, hR_img]; constructor
    · rintro ⟨k, w, ⟨_, hwQ⟩, rfl⟩; rw [← hhQC]; exact Set.mem_iUnion.mpr ⟨(e.symm k).2, w, hwQ, rfl⟩
    · intro hzC; rw [← hhQC] at hzC; obtain ⟨j, w, hwQ, rfl⟩ := Set.mem_iUnion.mp hzC
      have hwB : w ∈ B := by rw [← hQB]; exact Set.mem_iUnion.mpr ⟨j, hwQ⟩
      rw [← hgPB] at hwB; obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hwB
      refine ⟨e (i, j), ?_⟩; simp only [Equiv.symm_apply_apply]; exact ⟨w, ⟨hwi, hwQ⟩, rfl⟩

lemma paradoxical_of_equidecomp {A B : Set X} (hAB : Equidecomp G A B) (hB : IsParadoxical G B) :
    IsParadoxical G A := by
  have hBA : Equidecomp G B A := hAB.symm
  obtain ⟨n, P, g, hP_disj, hgP_disj, hPA, hgPB⟩ := hAB
  obtain ⟨B₁, B₂, hB_disj, hB_union, hB₁, hB₂⟩ := hB
  let pull : Set X → Set X := fun S => ⋃ i, P i ∩ ((g i)⁻¹ • ·) '' S
  have hpull_eq : ∀ S : Set X, S ⊆ B → Equidecomp G (pull S) S := fun S hSB => by
    refine ⟨n, fun i => P i ∩ ((g i)⁻¹ • ·) '' S, g,
      fun i j hij => (hP_disj i j hij).mono Set.inter_subset_left Set.inter_subset_left,
      fun i j hij => (hgP_disj i j hij).mono (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_left),
      rfl, ?_⟩
    ext y; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff]; constructor
    · rintro ⟨i, x, ⟨_, y', hy'S, rfl⟩, rfl⟩; simpa using hy'S
    · intro hyS; have hyB := hSB hyS; rw [← hgPB] at hyB
      obtain ⟨i, x, hxP, rfl⟩ := Set.mem_iUnion.mp hyB
      exact ⟨i, x, ⟨hxP, g i • x, hyS, by simp⟩, rfl⟩
  have hdisj : Disjoint (pull B₁) (pull B₂) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    obtain ⟨i, hxPi, y1, hy1, hy1x⟩ := Set.mem_iUnion.mp hx1
    obtain ⟨j, hxPj, y2, hy2, hy2x⟩ := Set.mem_iUnion.mp hx2
    have hij : i = j := by by_contra hne; exact Set.disjoint_left.mp (hP_disj i j hne) hxPi hxPj
    subst hij
    have hy_eq : y1 = y2 := (by rw [← hy1x, smul_inv_smul] : g i • x = y1).symm.trans (by rw [← hy2x, smul_inv_smul])
    exact Set.disjoint_left.mp hB_disj (hy_eq ▸ hy1) hy2
  have hunion : pull B₁ ∪ pull B₂ = A := by
    ext x; simp only [Set.mem_union, pull, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]; constructor
    · rintro (⟨i, hxP, _⟩ | ⟨i, hxP, _⟩) <;> (rw [← hPA]; exact Set.mem_iUnion.mpr ⟨i, hxP⟩)
    · intro hxA; rw [← hPA] at hxA; obtain ⟨i, hxP⟩ := Set.mem_iUnion.mp hxA
      have hgxB : g i • x ∈ B := by rw [← hgPB]; exact Set.mem_iUnion.mpr ⟨i, x, hxP, rfl⟩
      rw [← hB_union] at hgxB
      rcases hgxB with h1 | h2
      · exact Or.inl ⟨i, hxP, g i • x, h1, by simp⟩
      · exact Or.inr ⟨i, hxP, g i • x, h2, by simp⟩
  exact ⟨pull B₁, pull B₂, hdisj, hunion,
    (hpull_eq B₁ (hB_union ▸ Set.subset_union_left)).trans (hB₁.trans hBA),
    (hpull_eq B₂ (hB_union ▸ Set.subset_union_right)).trans (hB₂.trans hBA)⟩

lemma lift_SO3_to_Isom3 {A B : Set Vec3} (h : Equidecomp SO3 A B) : Equidecomp Isom3 A B := by
  obtain ⟨n, P, g, hP, hgP, hPA, hgPB⟩ := h
  have himg : ∀ k, (Isom3.ofSO3 (g k) • ·) '' P k = (g k • ·) '' P k := fun k => by
    ext x; simp [Set.mem_image, Isom3.ofSO3_smul]
  exact ⟨n, P, fun i => Isom3.ofSO3 (g i), hP, fun i j hij => by rw [himg i, himg j]; exact hgP i j hij,
    hPA, by simp_rw [himg]; exact hgPB⟩

end Equidecomp

/-! ## Section 4: The Hausdorff Paradox on `S² \ D` (1914) -/

def freeSubgroupSet : Set SO3 := {R | ∃ w : List Letter, IsReduced w ∧ evalWord w = R}
lemma one_mem_freeSubgroupSet : (1 : SO3) ∈ freeSubgroupSet := ⟨[], trivial, rfl⟩
lemma mul_mem_freeSubgroupSet {R₁ R₂ : SO3} (h₁ : R₁ ∈ freeSubgroupSet) (h₂ : R₂ ∈ freeSubgroupSet) :
    R₁ * R₂ ∈ freeSubgroupSet := by
  obtain ⟨w₁, _, rfl⟩ := h₁; obtain ⟨w₂, _, rfl⟩ := h₂
  exact ⟨reduceWord (w₁ ++ w₂), isReduced_reduceWord _, by rw [evalWord_reduceWord, evalWord_append]⟩
lemma inv_mem_freeSubgroupSet {R : SO3} (h : R ∈ freeSubgroupSet) : R⁻¹ ∈ freeSubgroupSet := by
  obtain ⟨w, _, rfl⟩ := h
  exact ⟨reduceWord (invWord w), isReduced_reduceWord _, by rw [evalWord_reduceWord, evalWord_invWord]⟩

def wordStart (l : Letter) : Set SO3 := {R | ∃ rest : List Letter, IsReduced (l :: rest) ∧ evalWord (l :: rest) = R}
def negPowA : Set SO3 := {R | ∃ n : ℕ, evalWord (List.replicate n Letter.ai) = R}
lemma isReduced_replicate_ai (n : ℕ) : IsReduced (List.replicate n Letter.ai) := by
  induction n with | zero => trivial | succ m ih => cases m with | zero => trivial | succ _ => exact ⟨by decide, ih⟩

theorem freeSubgroup_paradoxical :
    ∃ (A₁ A₂ B₁ B₂ : Set SO3),
      (A₁ ∪ A₂ ∪ B₁ ∪ B₂ = freeSubgroupSet) ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ B₁ ∧ Disjoint A₁ B₂ ∧
      Disjoint A₂ B₁ ∧ Disjoint A₂ B₂ ∧ Disjoint B₁ B₂ ∧
      Disjoint A₁ ((rotA * ·) '' A₂) ∧ A₁ ∪ (rotA * ·) '' A₂ = freeSubgroupSet ∧
      Disjoint B₁ ((rotB * ·) '' B₂) ∧ B₁ ∪ (rotB * ·) '' B₂ = freeSubgroupSet := by
  let A₁ : Set SO3 := wordStart .a ∪ negPowA
  let A₂ : Set SO3 := wordStart .ai \ negPowA
  let B₁ : Set SO3 := wordStart .b
  let B₂ : Set SO3 := wordStart .bi
  have hws_disj : ∀ l₁ l₂ : Letter, l₁ ≠ l₂ → Disjoint (wordStart l₁) (wordStart l₂) := fun l₁ l₂ hne => by
    rw [Set.disjoint_left]; rintro R ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, heq⟩
    exact hne (List.cons.inj (evalWord_inj_on_reduced hr₁ hr₂ heq.symm)).1
  have hneg_disj_ws : ∀ l : Letter, l ≠ .ai → Disjoint negPowA (wordStart l) := fun l hl => by
    rw [Set.disjoint_left]; rintro R ⟨n, rfl⟩ ⟨r, hr, heq⟩
    cases n with
    | zero => exact evalWord_ne_one_of_reduced_cons l r hr heq
    | succ m =>
      have := evalWord_inj_on_reduced (isReduced_replicate_ai (m + 1)) hr heq.symm
      exact hl (List.cons.inj this).1.symm
  have hA₁_sub : A₁ ⊆ freeSubgroupSet := by
    rintro R (⟨rest, hred, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨.a :: rest, hred, rfl⟩
    · exact ⟨List.replicate n .ai, isReduced_replicate_ai n, rfl⟩
  have hws_sub : ∀ l, wordStart l ⊆ freeSubgroupSet := fun l _ ⟨rest, hred, hr⟩ => ⟨l :: rest, hred, hr⟩
  have hrotA_shift : (rotA * ·) '' A₂ = freeSubgroupSet \ A₁ := by
    ext U; simp only [Set.mem_image, Set.mem_sdiff, A₁, A₂, Set.mem_union]; constructor
    · rintro ⟨R, ⟨⟨rest, hred, rfl⟩, hnotneg⟩, rfl⟩
      refine ⟨mul_mem_freeSubgroupSet ⟨[.a], trivial, by simp [evalWord, evalLetter]⟩ ⟨.ai :: rest, hred, rfl⟩, ?_⟩
      rw [show rotA * evalWord (.ai :: rest) = evalWord rest by simp [evalWord, evalLetter, ← mul_assoc]]
      rintro (⟨r', hr', heq⟩ | ⟨n, heq⟩)
      · have := evalWord_inj_on_reduced (isReduced_tail hred) hr' heq.symm; subst this; exact hred.1 rfl
      · have hrest := evalWord_inj_on_reduced (isReduced_tail hred) (isReduced_replicate_ai n) heq.symm
        exact hnotneg ⟨n + 1, by rw [List.replicate_succ, ← hrest]⟩
    · rintro ⟨⟨w, hw, rfl⟩, hnotA₁⟩
      have hred_ai : IsReduced (.ai :: w) := by
        cases w with | nil => trivial | cons l t =>
          refine ⟨?_, hw⟩; intro heq
          cases l with
          | a => exact hnotA₁ (Or.inl ⟨t, hw, rfl⟩)
          | _ => exact absurd heq (by decide)
      refine ⟨evalWord (.ai :: w), ⟨⟨w, hred_ai, rfl⟩, ?_⟩, by simp [evalWord, evalLetter, ← mul_assoc]⟩
      rintro ⟨n, hn⟩
      have hEq := evalWord_inj_on_reduced (isReduced_replicate_ai n) hred_ai hn
      cases n with
      | zero => exact List.cons_ne_nil _ _ hEq.symm
      | succ m => exact hnotA₁ (Or.inr ⟨m, by rw [(List.cons.inj hEq).2]⟩)
  have hrotB_shift : (rotB * ·) '' B₂ = freeSubgroupSet \ B₁ := by
    ext U; simp only [Set.mem_image, Set.mem_sdiff, B₁, B₂]; constructor
    · rintro ⟨R, ⟨rest, hred, rfl⟩, rfl⟩
      refine ⟨mul_mem_freeSubgroupSet ⟨[.b], trivial, by simp [evalWord, evalLetter]⟩ ⟨.bi :: rest, hred, rfl⟩, ?_⟩
      rw [show rotB * evalWord (.bi :: rest) = evalWord rest by simp [evalWord, evalLetter, ← mul_assoc]]
      rintro ⟨r', hr', heq⟩
      have := evalWord_inj_on_reduced (isReduced_tail hred) hr' heq.symm; subst this; exact hred.1 rfl
    · rintro ⟨⟨w, hw, rfl⟩, hnotB₁⟩
      have hred_bi : IsReduced (.bi :: w) := by
        cases w with | nil => trivial | cons l t =>
          refine ⟨?_, hw⟩; intro heq
          cases l with
          | b => exact hnotB₁ ⟨t, hw, rfl⟩
          | _ => exact absurd heq (by decide)
      exact ⟨evalWord (.bi :: w), ⟨w, hred_bi, rfl⟩, by simp [evalWord, evalLetter, ← mul_assoc]⟩
  refine ⟨A₁, A₂, B₁, B₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext R; simp only [Set.mem_union, A₁, A₂, B₁, B₂, Set.mem_sdiff]; constructor
    · rintro (((h | h) | h) | h)
      · exact hA₁_sub h
      · exact hws_sub .ai h.1
      · exact hws_sub .b h
      · exact hws_sub .bi h
    · rintro ⟨w, hw, rfl⟩; cases w with
      | nil => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨0, rfl⟩)))
      | cons l t => cases l with
        | a => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨t, hw, rfl⟩)))
        | ai => by_cases hneg : evalWord (.ai :: t) ∈ negPowA
                · exact Or.inl (Or.inl (Or.inl (Or.inr hneg)))
                · exact Or.inl (Or.inl (Or.inr ⟨⟨t, hw, rfl⟩, hneg⟩))
        | b => exact Or.inl (Or.inr ⟨t, hw, rfl⟩)
        | bi => exact Or.inr ⟨t, hw, rfl⟩
  · rw [Set.disjoint_left]; rintro R (ha | hneg) ⟨hai, hnotneg⟩
    · exact Set.disjoint_left.mp (hws_disj .a .ai (by decide)) ha hai
    · exact hnotneg hneg
  · exact Disjoint.union_left (hws_disj .a .b (by decide)) (hneg_disj_ws .b (by decide))
  · exact Disjoint.union_left (hws_disj .a .bi (by decide)) (hneg_disj_ws .bi (by decide))
  · exact (hws_disj .ai .b (by decide)).mono_left Set.sdiff_subset
  · exact (hws_disj .ai .bi (by decide)).mono_left Set.sdiff_subset
  · exact hws_disj .b .bi (by decide)
  · rw [hrotA_shift]; exact disjoint_sdiff_self_right
  · rw [hrotA_shift]; exact Set.union_sdiff_cancel hA₁_sub
  · rw [hrotB_shift]; exact disjoint_sdiff_self_right
  · rw [hrotB_shift]; exact Set.union_sdiff_cancel (hws_sub .b)

def polesD : Set Vec3 := ⋃ R ∈ (freeSubgroupSet \ {1}), {v ∈ S2 | R • v = v}

lemma countable_polesD : Set.Countable polesD := by
  haveI : Countable Letter := Function.Injective.countable (f := fun l : Letter => match l with
    | .a => (0 : ℕ) | .ai => 1 | .b => 2 | .bi => 3) fun x y h => by
      cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
  have hH_cnt : Set.Countable freeSubgroupSet :=
    (Set.countable_range evalWord).mono fun R hR => by obtain ⟨w, _, hw⟩ := hR; exact ⟨w, hw⟩
  exact (hH_cnt.mono Set.sdiff_subset).biUnion fun R hR => SO3.fixedPoints_S2_countable R hR.2

lemma polesD_subset_S2 : polesD ⊆ S2 := fun _ hv => by
  simp only [polesD, Set.mem_iUnion] at hv; obtain ⟨_, _, hvS, _⟩ := hv; exact hvS

lemma polesD_invariant {R : SO3} (hR : R ∈ freeSubgroupSet) {v : Vec3} : R • v ∈ polesD ↔ v ∈ polesD := by
  have hdir : ∀ {S : SO3}, S ∈ freeSubgroupSet → ∀ {u : Vec3}, u ∈ polesD → S • u ∈ polesD := by
    intro S hS u hu; simp only [polesD, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hu ⊢
    obtain ⟨T, ⟨hT, hT1⟩, huS, hTu⟩ := hu
    refine ⟨S * T * S⁻¹, ⟨mul_mem_freeSubgroupSet (mul_mem_freeSubgroupSet hS hT) (inv_mem_freeSubgroupSet hS), ?_⟩,
      (SO3.mem_S2_smul S u).mpr huS, by simp [mul_smul, hTu]⟩
    intro heq; exact hT1 (by have := congrArg (fun X => S⁻¹ * X * S) heq; simpa [mul_assoc] using this)
  exact ⟨fun h => by simpa using hdir (inv_mem_freeSubgroupSet hR) h, hdir hR⟩

theorem hausdorff_paradox_sphere : IsParadoxical SO3 (S2 \ polesD) := by
  obtain ⟨A₁, A₂, B₁, B₂, hcov, h12, h13, h14, h23, h24, h34, hA_disj, hA_cov, hB_disj, hB_cov⟩ :=
    freeSubgroup_paradoxical
  let rel : {v : Vec3 // v ∈ S2 \ polesD} → {v : Vec3 // v ∈ S2 \ polesD} → Prop :=
    fun x y => ∃ R ∈ freeSubgroupSet, R • x.1 = y.1
  have hrel_equiv : Equivalence rel :=
    ⟨fun x => ⟨1, one_mem_freeSubgroupSet, one_smul SO3 x.1⟩,
     fun ⟨R, hR, hxy⟩ => ⟨R⁻¹, inv_mem_freeSubgroupSet hR, by rw [← hxy, inv_smul_smul]⟩,
     fun ⟨R₁, hR₁, hxy⟩ ⟨R₂, hR₂, hyz⟩ => ⟨R₂ * R₁, mul_mem_freeSubgroupSet hR₂ hR₁, by rw [mul_smul, hxy, hyz]⟩⟩
  let s : Setoid {v : Vec3 // v ∈ S2 \ polesD} := ⟨rel, hrel_equiv⟩
  let M : Set Vec3 := {v | ∃ q : Quotient s, (Quotient.out q).1 = v}
  have hM_sub : M ⊆ S2 \ polesD := by rintro v ⟨q, rfl⟩; exact (Quotient.out q).2
  have huniq : ∀ v ∈ S2 \ polesD, ∃! p : {R : SO3 // R ∈ freeSubgroupSet} × {m : Vec3 // m ∈ M}, p.1.1 • p.2.1 = v := by
    intro v hv; let q : Quotient s := Quotient.mk s ⟨v, hv⟩
    obtain ⟨R, hR, hRv⟩ := Quotient.exact (Quotient.out_eq q)
    dsimp only at hRv
    refine ⟨⟨⟨R, hR⟩, ⟨(Quotient.out q).1, ⟨q, rfl⟩⟩⟩, hRv, ?_⟩
    rintro ⟨⟨R', hR'⟩, ⟨m', ⟨q', rfl⟩⟩⟩ hm'
    dsimp only at hm'
    have hq'_eq : q' = q := calc q' = Quotient.mk s (Quotient.out q') := (Quotient.out_eq q').symm
      _ = Quotient.mk s ⟨v, hv⟩ := Quotient.sound ⟨R', hR', hm'⟩
    subst hq'_eq
    have hR_eq : R' = R := by
      by_contra hne
      have hfix : (R⁻¹ * R') • (Quotient.out q).1 = (Quotient.out q).1 := by
        rw [mul_smul, hm', ← hRv, inv_smul_smul]
      exact (Quotient.out q).2.2 (by
        simp only [polesD, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨R⁻¹ * R', ⟨mul_mem_freeSubgroupSet (inv_mem_freeSubgroupSet hR) hR', fun h1 => hne (inv_mul_eq_one.mp h1).symm⟩,
          (Quotient.out q).2.1, hfix⟩)
    subst hR_eq; rfl
  let actSet : Set SO3 → Set Vec3 := fun T => {v | ∃ R ∈ T, ∃ m ∈ M, R • m = v}
  have hact_disj : ∀ {T₁ T₂ : Set SO3}, T₁ ⊆ freeSubgroupSet → T₂ ⊆ freeSubgroupSet →
      Disjoint T₁ T₂ → Disjoint (actSet T₁) (actSet T₂) := fun hT₁ hT₂ hdisj => by
    rw [Set.disjoint_left]; rintro v ⟨R₁, hR₁, m₁, hm₁, rfl⟩ ⟨R₂, hR₂, m₂, hm₂, heq⟩
    have hv : R₁ • m₁ ∈ S2 \ polesD :=
      ⟨(SO3.mem_S2_smul R₁ m₁).mpr (hM_sub hm₁).1, fun hD => (hM_sub hm₁).2 ((polesD_invariant (hT₁ hR₁)).mp hD)⟩
    obtain ⟨p, _, hp_uniq⟩ := huniq (R₁ • m₁) hv
    have hReq : R₁ = R₂ := congrArg (fun x => x.1.1) ((hp_uniq ⟨⟨R₁, hT₁ hR₁⟩, ⟨m₁, hm₁⟩⟩ rfl).trans
      (hp_uniq ⟨⟨R₂, hT₂ hR₂⟩, ⟨m₂, hm₂⟩⟩ heq).symm)
    exact Set.disjoint_left.mp hdisj (hReq ▸ hR₁) hR₂
  have hact_union : ∀ T₁ T₂ : Set SO3, actSet (T₁ ∪ T₂) = actSet T₁ ∪ actSet T₂ := fun T₁ T₂ => by
    ext v; simp only [actSet, Set.mem_union, Set.mem_ofPred_eq]; aesop
  have hact_img : ∀ (g : SO3) (T : Set SO3), (g • ·) '' actSet T = actSet ((g * ·) '' T) := fun g T => by
    ext v; simp only [Set.mem_image, actSet, Set.mem_ofPred_eq]; constructor
    · rintro ⟨_, ⟨R, hR, m, hm, rfl⟩, rfl⟩
      exact ⟨g * R, ⟨R, hR, rfl⟩, m, hm, mul_smul g R m⟩
    · rintro ⟨_, ⟨R, hR, rfl⟩, m, hm, rfl⟩
      exact ⟨R • m, ⟨R, hR, m, hm, rfl⟩, (mul_smul g R m).symm⟩
  have hact_full : actSet freeSubgroupSet = S2 \ polesD := by
    ext v; constructor
    · rintro ⟨R, hR, m, hm, rfl⟩
      exact ⟨(SO3.mem_S2_smul R m).mpr (hM_sub hm).1, fun hD => (hM_sub hm).2 ((polesD_invariant hR).mp hD)⟩
    · intro hv; obtain ⟨⟨⟨R, hR⟩, ⟨m, hm⟩⟩, hRm, _⟩ := huniq v hv; exact ⟨R, hR, m, hm, hRm⟩
  have hA₁_sub : A₁ ⊆ freeSubgroupSet := fun x hx => hcov ▸ Or.inl (Or.inl (Or.inl hx))
  have hA₂_sub : A₂ ⊆ freeSubgroupSet := fun x hx => hcov ▸ Or.inl (Or.inl (Or.inr hx))
  have hB₁_sub : B₁ ⊆ freeSubgroupSet := fun x hx => hcov ▸ Or.inl (Or.inr hx)
  have hB₂_sub : B₂ ⊆ freeSubgroupSet := fun x hx => hcov ▸ Or.inr hx
  refine ⟨actSet (A₁ ∪ A₂), actSet (B₁ ∪ B₂),
    hact_disj (Set.union_subset hA₁_sub hA₂_sub) (Set.union_subset hB₁_sub hB₂_sub)
      (Disjoint.union_left (Disjoint.union_right h13 h14) (Disjoint.union_right h23 h24)),
    by rw [← hact_union, ← hact_full]; congr 1; rw [← hcov]; ext R; simp only [Set.mem_union]; tauto,
    Equidecomp.of_two_pieces (hact_disj hA₁_sub hA₂_sub h12)
      (by rw [hact_img]; exact hact_disj hA₁_sub (hA_cov ▸ Set.subset_union_right) hA_disj)
      (hact_union A₁ A₂).symm (by rw [hact_img, ← hact_union, hA_cov, hact_full]),
    Equidecomp.of_two_pieces (hact_disj hB₁_sub hB₂_sub h34)
      (by rw [hact_img]; exact hact_disj hB₁_sub (hB_cov ▸ Set.subset_union_right) hB_disj)
      (hact_union B₁ B₂).symm (by rw [hact_img, ← hact_union, hB_cov, hact_full])⟩

/-! ## Section 5: Countable Absorption & Banach–Tarski on `S²` and `B³` -/

noncomputable def rotZ (θ : ℝ) : SO3 where
  mat := Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]
  orth := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons]
      try linarith [Real.cos_sq_add_sin_sq θ]; try ring
  det_one := by
    rw [Matrix.det_fin_three]
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons]
    ring_nf; linarith [Real.cos_sq_add_sin_sq θ]

noncomputable def rotX (α : ℝ) : SO3 where
  mat := Matrix.of ![![1, 0, 0], ![0, Real.cos α, -Real.sin α], ![0, Real.sin α, Real.cos α]]
  orth := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons]
      try linarith [Real.cos_sq_add_sin_sq α]; try ring
  det_one := by
    rw [Matrix.det_fin_three]
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons]
    ring_nf; linarith [Real.cos_sq_add_sin_sq α]

lemma rotZ_zero : rotZ 0 = 1 := by
  apply SO3.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [SO3.one_mat, rotZ, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
lemma rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ := by
  apply SO3.ext; apply Matrix.ext; intro i j
  rw [SO3.mul_mat, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Real.cos_add, Real.sin_add] <;> ring
lemma rotZ_inv (θ : ℝ) : (rotZ θ)⁻¹ = rotZ (-θ) :=
  inv_eq_of_mul_eq_one_left (by rw [← rotZ_add, neg_add_cancel, rotZ_zero])

theorem equidecomp_S2_sdiff_countable {D : Set Vec3} (hD_sub : D ⊆ S2) (hD_cnt : Set.Countable D) :
    Equidecomp SO3 S2 (S2 \ D) := by
  have hR_unc : ¬ Set.Countable (Set.univ : Set ℝ) := fun h =>
    not_lt_of_ge (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp h))
      (by rw [Cardinal.mk_real]; exact Cardinal.aleph0_lt_continuum)
  let e₃ : Vec3 := ![0, 0, 1]
  have hrotX2 : ∀ α : ℝ, (rotX α • e₃) 2 = Real.cos α := fun α => by
    simp [SO3.smul_def, rotX, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons]
  have hα_ex : ∃ α : ℝ, rotX α • e₃ ∉ D ∧ -(rotX α • e₃) ∉ D := by
    let g : ℝ → Vec3 := fun x => rotX (Real.pi / 2 + Real.arctan x) • e₃
    have hg_inj : Function.Injective g := fun a b heq => by
      have h2 : Real.cos (Real.pi / 2 + Real.arctan a) = Real.cos (Real.pi / 2 + Real.arctan b) := by
        have h := congrFun heq 2
        dsimp only [g] at h
        rwa [hrotX2, hrotX2] at h
      have ha1 := Real.neg_pi_div_two_lt_arctan a
      have ha2 := Real.arctan_lt_pi_div_two a
      have hb1 := Real.neg_pi_div_two_lt_arctan b
      have hb2 := Real.arctan_lt_pi_div_two b
      have harg := Real.injOn_cos
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
      exact Real.arctan_strictMono.injective (by linarith)
    have hbad_cnt : Set.Countable (g ⁻¹' (D ∪ Neg.neg '' D)) :=
      (hD_cnt.union (hD_cnt.image Neg.neg)).preimage hg_inj
    have hex_x : ∃ x : ℝ, x ∉ g ⁻¹' (D ∪ Neg.neg '' D) := by
      by_contra hall; push Not at hall
      exact hR_unc (hbad_cnt.mono fun x _ => hall x)
    obtain ⟨x, hx⟩ := hex_x
    exact ⟨Real.pi / 2 + Real.arctan x, fun h => hx (Or.inl h), fun h => hx (Or.inr ⟨-(g x), h, neg_neg _⟩)⟩
  obtain ⟨α, hα1, hα2⟩ := hα_ex
  let D' : Set Vec3 := ((rotX α)⁻¹ • ·) '' D
  have hD'_cnt : Set.Countable D' := hD_cnt.image _
  have hD'_off_z : ∀ p ∈ D', 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rintro p ⟨q, hqD, rfl⟩
    have hp_eq : ((rotX α)⁻¹ • q) 0 ^ 2 + ((rotX α)⁻¹ • q) 1 ^ 2 + ((rotX α)⁻¹ • q) 2 ^ 2 = 1 := by
      have : normSq ((rotX α)⁻¹ • q) = 1 := (SO3.mem_S2_smul _ q).mpr (hD_sub hqD)
      unfold normSq dot3 at this; linarith
    by_contra hle; push Not at hle
    have h0 : ((rotX α)⁻¹ • q) 0 = 0 := by nlinarith [sq_nonneg (((rotX α)⁻¹ • q) 0), sq_nonneg (((rotX α)⁻¹ • q) 1)]
    have h1 : ((rotX α)⁻¹ • q) 1 = 0 := by nlinarith [sq_nonneg (((rotX α)⁻¹ • q) 0), sq_nonneg (((rotX α)⁻¹ • q) 1)]
    rcases sq_eq_one_iff.mp (by nlinarith : ((rotX α)⁻¹ • q) 2 ^ 2 = 1) with h2 | h2
    · have hp_e3 : (rotX α)⁻¹ • q = e₃ := by ext i; fin_cases i <;> simp [e₃, h0, h1, h2]
      exact hα1 ((by rw [← hp_e3, smul_inv_smul] : q = rotX α • e₃) ▸ hqD)
    · have hp_ne3 : (rotX α)⁻¹ • q = -e₃ := by ext i; fin_cases i <;> simp [e₃, h0, h1, h2]
      exact hα2 ((by rw [← SO3.smul_neg, ← hp_ne3, smul_inv_smul] : q = -(rotX α • e₃)) ▸ hqD)
  let Bad : ℕ → Vec3 → Vec3 → Set ℝ := fun n p q => {θ : ℝ | rotZ ((n + 1 : ℕ) * θ) • p = q}
  have hBad_cnt : ∀ n (p : Vec3), p ∈ D' → ∀ q : Vec3, Set.Countable (Bad n p q) := fun n p hpD' q => by
    by_cases hemp : (Bad n p q).Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hemp
      have hsub : Bad n p q ⊆ Set.range (fun k : ℤ => θ₀ + (k : ℝ) * (2 * Real.pi) / ((n + 1 : ℕ) : ℝ)) := fun θ hθ => by
        have hfix : rotZ (((n + 1 : ℕ) : ℝ) * (θ - θ₀)) • p = p := by
          have h2 := congrArg (fun v => (rotZ ((n + 1 : ℕ) * θ₀))⁻¹ • v) (hθ.trans hθ₀.symm)
          rw [inv_smul_smul, ← mul_smul, rotZ_inv, ← rotZ_add] at h2; convert h2 using 2; ring
        have hcos1 : Real.cos (((n + 1 : ℕ) : ℝ) * (θ - θ₀)) = 1 := by
          have hx0 := congrFun hfix 0; have hx1 := congrFun hfix 1
          simp [SO3.smul_def, rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons] at hx0 hx1
          have hrad := hD'_off_z p hpD'
          have hprod : (p 0 ^ 2 + p 1 ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * (θ - θ₀)) =
              p 0 ^ 2 + p 1 ^ 2 := by
            calc (p 0 ^ 2 + p 1 ^ 2) * Real.cos (((n + 1 : ℕ) : ℝ) * (θ - θ₀))
                = p 0 * (Real.cos (((n + 1 : ℕ) : ℝ) * (θ - θ₀)) * p 0 +
                    -(Real.sin (((n + 1 : ℕ) : ℝ) * (θ - θ₀)) * p 1)) +
                  p 1 * (Real.sin (((n + 1 : ℕ) : ℝ) * (θ - θ₀)) * p 0 +
                    Real.cos (((n + 1 : ℕ) : ℝ) * (θ - θ₀)) * p 1) := by ring
              _ = p 0 * p 0 + p 1 * p 1 := by push_cast; rw [hx0, hx1]
              _ = p 0 ^ 2 + p 1 ^ 2 := by ring
          nlinarith
        obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp (hcos1.trans Real.cos_zero.symm)
        · refine ⟨-k, ?_⟩
          push_cast at hk ⊢
          have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn_ne]; linarith
        · refine ⟨k, ?_⟩
          push_cast at hk ⊢
          have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn_ne]; linarith
      exact (Set.countable_range _).mono hsub
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp]; exact Set.countable_empty
  have hAllBad_cnt : Set.Countable (⋃ n : ℕ, ⋃ p ∈ D', ⋃ q ∈ D', Bad n p q) :=
    Set.countable_iUnion fun n => hD'_cnt.biUnion fun p hp => hD'_cnt.biUnion fun q _ => hBad_cnt n p hp q
  have hθ_ex : ∃ θ : ℝ, θ ∉ (⋃ n : ℕ, ⋃ p ∈ D', ⋃ q ∈ D', Bad n p q) := by
    by_contra hall; push Not at hall
    exact hR_unc (hAllBad_cnt.mono fun x _ => hall x)
  obtain ⟨θ, hθ_good⟩ := hθ_ex
  let R : SO3 := rotX α * rotZ θ * (rotX α)⁻¹
  have hR_pow : ∀ k : ℕ, R ^ k = rotX α * rotZ (k * θ) * (rotX α)⁻¹ := fun k => by
    induction k with
    | zero => simp [rotZ_zero]
    | succ m ih =>
      rw [pow_succ, ih]
      dsimp only [R]
      calc rotX α * rotZ (↑m * θ) * (rotX α)⁻¹ * (rotX α * rotZ θ * (rotX α)⁻¹)
          = rotX α * (rotZ (↑m * θ) * ((rotX α)⁻¹ * rotX α * rotZ θ)) * (rotX α)⁻¹ := by simp only [mul_assoc]
        _ = rotX α * (rotZ (↑m * θ) * rotZ θ) * (rotX α)⁻¹ := by rw [inv_mul_cancel, one_mul]
        _ = rotX α * rotZ (↑(m + 1) * θ) * (rotX α)⁻¹ := by
            rw [← rotZ_add, show (m : ℝ) * θ + θ = ((m + 1 : ℕ) : ℝ) * θ by push_cast; ring]
  have hdisj_iter : ∀ n : ℕ, ∀ p ∈ D, R ^ (n + 1) • p ∉ D := fun n p hpD hmemD => hθ_good (by
    simp only [Set.mem_iUnion, Bad, Set.mem_ofPred_eq]
    refine ⟨n, (rotX α)⁻¹ • p, ⟨p, hpD, rfl⟩, (rotX α)⁻¹ • (R ^ (n + 1) • p),
      ⟨R ^ (n + 1) • p, hmemD, rfl⟩, ?_⟩
    rw [hR_pow (n + 1)]; simp [mul_smul])
  let E : Set Vec3 := ⋃ k : ℕ, (R ^ k • ·) '' D
  have hE_sub : E ⊆ S2 := fun v hv => by
    obtain ⟨k, p, hpD, rfl⟩ := Set.mem_iUnion.mp hv; exact (SO3.mem_S2_smul (R ^ k) p).mpr (hD_sub hpD)
  have hRE_eq : (R • ·) '' E = E \ D := by
    ext v; simp only [Set.mem_image, Set.mem_sdiff, E, Set.mem_iUnion]; constructor
    · rintro ⟨_, ⟨k, p, hpD, rfl⟩, rfl⟩
      rw [show R • (R ^ k • p) = R ^ (k + 1) • p by rw [← mul_smul, pow_succ']]
      exact ⟨⟨k + 1, p, hpD, rfl⟩, hdisj_iter k p hpD⟩
    · rintro ⟨⟨k, p, hpD, rfl⟩, hnotD⟩
      cases k with
      | zero => simp at hnotD; exact (hnotD hpD).elim
      | succ m => exact ⟨R ^ m • p, ⟨m, p, hpD, rfl⟩, by rw [← mul_smul, pow_succ']⟩
  have hDE : D ⊆ E := fun y hy => Set.mem_iUnion.mpr ⟨0, ⟨y, hy, by simp⟩⟩
  exact Equidecomp.absorb_orbit hDE hE_sub hRE_eq

theorem banach_tarski_sphere : IsParadoxical SO3 S2 :=
  (equidecomp_S2_sdiff_countable polesD_subset_S2 countable_polesD).paradoxical_of_equidecomp
    hausdorff_paradox_sphere

noncomputable def radialProj (v : Vec3) : Vec3 := (1 / Real.sqrt (normSq v)) • v

lemma radialProj_mem_S2 {v : Vec3} (hv : v ≠ 0) : radialProj v ∈ S2 := by
  have hpos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm (mt (normSq_eq_zero_iff v).mp hv))
  change normSq ((1 / Real.sqrt (normSq v)) • v) = 1
  rw [normSq_smul, one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

lemma radialProj_smul_SO3 (R : SO3) (v : Vec3) : radialProj (R • v) = R • radialProj v := by
  unfold radialProj; rw [SO3.normSq_smul_SO3, SO3.smul_smul_real]

lemma equidecomp_radial_cone {A B : Set Vec3} (h : Equidecomp SO3 A B) :
    Equidecomp SO3 {v ∈ B3Punct | radialProj v ∈ A} {v ∈ B3Punct | radialProj v ∈ B} := by
  obtain ⟨n, P, g, hP_disj, hgP_disj, hPA, hgPB⟩ := h
  let cone : Set Vec3 → Set Vec3 := fun S => {v ∈ B3Punct | radialProj v ∈ S}
  have hcone_img : ∀ (R : SO3) (S : Set Vec3), (R • ·) '' cone S = cone ((R • ·) '' S) := fun R S => by
    ext v; simp only [Set.mem_image, cone, B3Punct, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]; constructor
    · rintro ⟨u, ⟨⟨huB, hu0⟩, huS⟩, rfl⟩
      refine ⟨⟨(SO3.mem_B3_smul R u).mpr huB, fun h0 => hu0 (by simpa [SO3.smul_zero] using congrArg (R⁻¹ • ·) h0)⟩,
        by rw [radialProj_smul_SO3]; exact ⟨radialProj u, huS, rfl⟩⟩
    · rintro ⟨⟨hvB, hv0⟩, w, hwS, hRw⟩
      refine ⟨R⁻¹ • v, ⟨⟨(SO3.mem_B3_smul R⁻¹ v).mpr hvB,
        fun h0 => hv0 (by simpa [SO3.smul_zero] using congrArg (R • ·) h0)⟩,
        by rw [radialProj_smul_SO3, ← hRw, inv_smul_smul]; exact hwS⟩, smul_inv_smul R v⟩
  refine ⟨n, fun i => cone (P i), g,
    fun i j hij => Set.disjoint_left.mpr fun v h1 h2 => Set.disjoint_left.mp (hP_disj i j hij) h1.2 h2.2,
    fun i j hij => by rw [hcone_img, hcone_img]; exact Set.disjoint_left.mpr fun v h1 h2 => Set.disjoint_left.mp (hgP_disj i j hij) h1.2 h2.2,
    by ext v; simp only [Set.mem_iUnion, cone, Set.mem_ofPred_eq]; rw [← hPA, Set.mem_iUnion]; aesop,
    by ext v; simp only [Set.mem_iUnion, hcone_img, cone, Set.mem_ofPred_eq]; rw [← hgPB, Set.mem_iUnion]; aesop⟩

theorem banach_tarski_punctured_ball : IsParadoxical SO3 B3Punct := by
  obtain ⟨A₁, A₂, hdisj, hunion, hA₁, hA₂⟩ := banach_tarski_sphere
  let cone : Set Vec3 → Set Vec3 := fun S => {v ∈ B3Punct | radialProj v ∈ S}
  have hcone_S2 : cone S2 = B3Punct := by
    ext v; simp only [cone, Set.mem_ofPred_eq, and_iff_left_iff_imp]; exact fun hv => radialProj_mem_S2 hv.2
  refine ⟨cone A₁, cone A₂,
    Set.disjoint_left.mpr fun v h1 h2 => Set.disjoint_left.mp hdisj h1.2 h2.2,
    by ext v; simp only [Set.mem_union, cone, Set.mem_ofPred_eq]; constructor
       · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
       · intro hv; have hpS := radialProj_mem_S2 hv.2; rw [← hunion] at hpS
         exact hpS.elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩),
    hcone_S2 ▸ equidecomp_radial_cone hA₁, hcone_S2 ▸ equidecomp_radial_cone hA₂⟩

theorem equidecomp_B3_B3Punct : Equidecomp Isom3 B3 B3Punct := by
  let c : Vec3 := ![0, (1 : ℝ) / 4, 0]
  let T : Isom3 := ⟨rotA, c - rotA • c⟩
  have hT_smul : ∀ v : Vec3, T • v = rotA • (v - c) + c := fun v => by
    change rotA • v + (c - rotA • c) = rotA • (v - c) + c; rw [SO3.smul_sub]; ext i; simp; ring
  have hT_pow_smul : ∀ (k : ℕ) (v : Vec3), T ^ k • v = rotA ^ k • (v - c) + c := fun k v => by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ih, hT_smul]; simp [add_sub_cancel_right, ← mul_smul, pow_succ']
  have hT_pow_zero_mem : ∀ k : ℕ, T ^ k • (0 : Vec3) ∈ B3 := fun k => by
    rw [hT_pow_smul, zero_sub]; change normSq (rotA ^ k • (-c) + c) ≤ 1
    have h1 := normSq_add_le (rotA ^ k • (-c)) c
    have h2 : normSq (rotA ^ k • (-c)) = normSq c := by rw [SO3.normSq_smul_SO3]; simp [normSq, dot3]
    have hc : normSq c = 1 / 16 := by simp [c, normSq, dot3]; norm_num
    linarith
  have hT_pow_zero_ne : ∀ n : ℕ, T ^ (n + 1) • (0 : Vec3) ≠ 0 := fun n heq => by
    rw [hT_pow_smul, zero_sub] at heq
    have hfix_c : rotA ^ (n + 1) • c = c := by
      have h1 : -(rotA ^ (n + 1) • c) + c = 0 := by rwa [SO3.smul_neg] at heq
      ext i; have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi; linarith
    let e₂ : Vec3 := ![0, 1, 0]; let e₃ : Vec3 := ![0, 0, 1]
    have hfix_e2 : rotA ^ (n + 1) • e₂ = e₂ := by
      rw [show e₂ = (4 : ℝ) • c by ext i; fin_cases i <;> simp [e₂, c], SO3.smul_smul_real, hfix_c]
    have hfix_e3 : rotA ^ (n + 1) • e₃ = e₃ := by
      have hrotA_e3 : rotA • e₃ = e₃ := by
        ext i; fin_cases i <;>
          simp [SO3.smul_def, rotA, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons]
      clear hfix_c hfix_e2 heq; induction (n + 1) with | zero => simp | succ m ih => rw [pow_succ', mul_smul, ih, hrotA_e3]
    exact rotA_pow_ne_one (Nat.succ_pos n) ((rotA ^ (n + 1)).eq_one_of_fixes_two_noncollinear
      (by simp [S2, normSq, dot3, e₂]) (by simp [S2, normSq, dot3, e₃])
      (fun h => by have := congrFun h 2; simp [e₂, e₃] at this)
      (fun h => by have := congrFun h 2; simp [e₂, e₃] at this) hfix_e2 hfix_e3)
  let E₀ : Set Vec3 := {v | ∃ k : ℕ, T ^ k • (0 : Vec3) = v}
  have hE₀_sub : E₀ ⊆ B3 := by rintro v ⟨k, rfl⟩; exact hT_pow_zero_mem k
  have hTE₀ : (T • ·) '' E₀ = E₀ \ {0} := by
    ext v; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, E₀, Set.mem_ofPred_eq]; constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [show T • (T ^ k • (0 : Vec3)) = T ^ (k + 1) • (0 : Vec3) by rw [← mul_smul, pow_succ']]
      exact ⟨⟨k + 1, rfl⟩, hT_pow_zero_ne k⟩
    · rintro ⟨⟨k, rfl⟩, hne0⟩; cases k with
      | zero => simp at hne0
      | succ m => exact ⟨T ^ m • (0 : Vec3), ⟨m, rfl⟩, by rw [← mul_smul, pow_succ']⟩
  exact Equidecomp.absorb_orbit (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨0, by simp⟩) hE₀_sub hTE₀

theorem banach_tarski_ball : IsParadoxical Isom3 B3 := by
  obtain ⟨A₁, A₂, hdisj, hunion, h₁, h₂⟩ := banach_tarski_punctured_ball
  exact equidecomp_B3_B3Punct.paradoxical_of_equidecomp
    ⟨A₁, A₂, hdisj, hunion, h₁.lift_SO3_to_Isom3, h₂.lift_SO3_to_Isom3⟩

theorem no_finitely_additive_isom_invariant_measure :
    ¬ ∃ μ : Set Vec3 → ℝ,
        (μ ∅ = 0) ∧ (∀ A B : Set Vec3, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
        (∀ (g : Isom3) (A : Set Vec3), μ ((g • ·) '' A) = μ A) ∧ (μ B3 = 1) := by
  rintro ⟨μ, hμ0, hμadd, hμinv, hμB3⟩
  have hμ_fin : ∀ (n : ℕ) (P : Fin n → Set Vec3),
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) → μ (⋃ i, P i) = ∑ i : Fin n, μ (P i) := fun n => by
    induction n with
    | zero => intro P _; simpa using hμ0
    | succ m ih =>
      intro P hdisj
      have hunion : (⋃ i : Fin (m + 1), P i) = P 0 ∪ ⋃ j : Fin m, P j.succ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union]; constructor
        · rintro ⟨i, hi⟩; refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
        · rintro (h0 | ⟨j, hj⟩); exact ⟨0, h0⟩; exact ⟨j.succ, hj⟩
      have hdisj0 : Disjoint (P 0) (⋃ j : Fin m, P j.succ) := by
        rw [Set.disjoint_left]; intro x hx0 hxs; obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxs
        exact Set.disjoint_left.mp (hdisj 0 j.succ (Fin.succ_ne_zero j).symm) hx0 hxj
      rw [hunion, hμadd _ _ hdisj0, Fin.sum_univ_succ]; congr 1
      exact ih (fun j => P j.succ) fun i j hij => hdisj i.succ j.succ (fun h => hij (Fin.succ_injective m h))
  have hμ_eq : ∀ {A B : Set Vec3}, Equidecomp Isom3 A B → μ A = μ B := by
    rintro A B ⟨n, P, g, hP, hgP, rfl, rfl⟩
    rw [hμ_fin n P hP, hμ_fin n (fun i => (g i • ·) '' P i) hgP]
    exact Finset.sum_congr rfl fun i _ => (hμinv (g i) (P i)).symm
  obtain ⟨A₁, A₂, hdisj, hunion, hA₁, hA₂⟩ := banach_tarski_ball
  have h1 : μ B3 = μ A₁ + μ A₂ := by rw [← hunion, hμadd A₁ A₂ hdisj]
  rw [hμ_eq hA₁, hμ_eq hA₂, hμB3] at h1; linarith

end BanachTarskiParadox
