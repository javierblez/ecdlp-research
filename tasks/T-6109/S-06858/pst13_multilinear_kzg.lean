import Mathlib

open scoped BigOperators

variable {F : Type*} [Field F] {n : ℕ}

/-- Multilinear Lagrange factor for one Boolean coordinate. -/
def boolFactor (b : Bool) (x : F) : F :=
  if b then x else 1 - x

/-- Equality basis on the Boolean hypercube. -/
def eqBasis (w : Fin n → Bool) (x : Fin n → F) : F :=
  ∏ i : Fin n, boolFactor (w i) (x i)

/-- Multilinear extension of `f` restricted to the Boolean points in `H`. -/
def mle (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F) (x : Fin n → F) : F :=
  ∑ w ∈ H, f w * eqBasis w x

/-- Point that has already replaced the coordinates before `m` by `τ`. -/
def pathPoint (τ z : Fin n → F) (m : ℕ) : Fin n → F :=
  fun i => if i.1 < m then τ i else z i

/-- Replace one coordinate. -/
def setCoord (x : Fin n → F) (k : Fin n) (b : F) : Fin n → F :=
  fun i => if i = k then b else x i

/-- Hybrid-point quotient for coordinate `k`. -/
def pstQuot (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F) (τ z : Fin n → F) (k : Fin n) : F :=
  mle H f (setCoord (pathPoint τ z k.1) k (1 : F)) - mle H f (setCoord (pathPoint τ z k.1) k (0 : F))

lemma boolFactor_affine (b : Bool) (t : F) :
    boolFactor b t = (1 - t) * boolFactor b (0 : F) + t * boolFactor b (1 : F) := by
  cases b <;> simp [boolFactor]

lemma eqBasis_setCoord (w : Fin n → Bool) (x : Fin n → F) (k : Fin n) (t : F) :
    eqBasis w (setCoord x k t) =
      boolFactor (w k) t * ∏ i ∈ Finset.univ.erase k, boolFactor (w i) (x i) := by
  unfold eqBasis
  have hk : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  rw [← Finset.mul_prod_erase Finset.univ (fun i => boolFactor (w i) (setCoord x k t i)) hk]
  congr 1
  · simp [setCoord]
  · refine Finset.prod_congr rfl ?_
    intro i hi
    have : i ≠ k := Finset.ne_of_mem_erase hi
    simp [setCoord, this]

lemma eqBasis_affine (w : Fin n → Bool) (x : Fin n → F) (k : Fin n) (t : F) :
    eqBasis w (setCoord x k t) =
      (1 - t) * eqBasis w (setCoord x k (0 : F)) + t * eqBasis w (setCoord x k (1 : F)) := by
  rw [eqBasis_setCoord, eqBasis_setCoord, eqBasis_setCoord]
  rw [boolFactor_affine (w k) t]
  ring

lemma mle_affine (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F)
    (x : Fin n → F) (k : Fin n) (t : F) :
    mle H f (setCoord x k t) =
      (1 - t) * mle H f (setCoord x k (0 : F)) + t * mle H f (setCoord x k (1 : F)) := by
  unfold mle
  have hterm : ∀ w, f w * eqBasis w (setCoord x k t) =
      (1 - t) * (f w * eqBasis w (setCoord x k (0 : F))) +
        t * (f w * eqBasis w (setCoord x k (1 : F))) := by
    intro w
    rw [eqBasis_affine]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma pathPoint_zero (τ z : Fin n → F) : pathPoint τ z 0 = z := by
  funext i
  simp [pathPoint]

lemma pathPoint_full (τ z : Fin n → F) : pathPoint τ z n = τ := by
  funext i
  have : i.1 < n := i.2
  simp [pathPoint, this]

lemma pathPoint_step_z (τ z : Fin n → F) (k : Fin n) :
    pathPoint τ z k.1 = setCoord (pathPoint τ z k.1) k (z k) := by
  funext i
  by_cases h : i = k
  · subst h
    simp [pathPoint, setCoord]
  · simp [setCoord, h]

lemma pathPoint_step_τ (τ z : Fin n → F) (k : Fin n) :
    pathPoint τ z (k.1 + 1) = setCoord (pathPoint τ z k.1) k (τ k) := by
  funext i
  by_cases h : i = k
  · subst h
    simp [pathPoint, setCoord]
  · simp [setCoord, h, pathPoint]
    by_cases hi : i < k
    · have hle : i ≤ k := le_of_lt hi
      simp [hi, hle]
    · have hnle : ¬ i ≤ k := by
        intro hle
        exact hi (lt_of_le_of_ne hle h)
      simp [hi, hnle]

lemma mle_step (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F) (τ z : Fin n → F) (k : Fin n) :
    mle H f (pathPoint τ z (k.1 + 1)) - mle H f (pathPoint τ z k.1) =
      (τ k - z k) * pstQuot H f τ z k := by
  have hz := pathPoint_step_z τ z k
  have hτ := pathPoint_step_τ τ z k
  rw [hz, hτ]
  have h1 := mle_affine H f (pathPoint τ z k.1) k (τ k)
  have h0 := mle_affine H f (pathPoint τ z k.1) k (z k)
  unfold pstQuot
  rw [h1, h0]
  ring

lemma telescope (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F) (τ z : Fin n → F) :
    mle H f (pathPoint τ z n) - mle H f (pathPoint τ z 0) =
      ∑ k : Fin n, (mle H f (pathPoint τ z (k.1 + 1)) - mle H f (pathPoint τ z k.1)) := by
  -- Prove the stronger statement for every prefix length m ≤ n.
  have aux : ∀ m, m ≤ n →
      mle H f (pathPoint τ z m) - mle H f (pathPoint τ z 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < m),
          (mle H f (pathPoint τ z (k.1 + 1)) - mle H f (pathPoint τ z k.1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have hmn : m < n := Nat.lt_of_succ_le hm
      let k : Fin n := ⟨m, hmn⟩
      have ih' := ih hm'
      have hfilter :
          Finset.univ.filter (fun j : Fin n => j.1 < m + 1) =
            insert k (Finset.univ.filter (fun j : Fin n => j.1 < m)) := by
        ext j
        constructor
        · intro hj
          have hj' : j.1 < m + 1 := (Finset.mem_filter.mp hj).2
          have hsplit : j.1 < m ∨ j.1 = m := Nat.lt_succ_iff_lt_or_eq.mp hj'
          cases hsplit with
          | inl hlt =>
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
          | inr heq =>
            exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
        · intro hj
          rcases Finset.mem_insert.mp hj with heq | hmem
          · subst heq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, Nat.lt_succ_self m⟩
          · have hlt : j.1 < m := (Finset.mem_filter.mp hmem).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_succ_of_lt hlt⟩
      have hknot : k ∉ Finset.univ.filter (fun j : Fin n => j.1 < m) := by
        simp [k]
      rw [hfilter, Finset.sum_insert hknot, ← ih']
      ring
  have := aux n le_rfl
  have hfilter : Finset.univ.filter (fun k : Fin n => k.1 < n) = Finset.univ := by
    ext k
    constructor
    · intro _
      exact Finset.mem_univ k
    · intro _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, k.2⟩
  simpa [hfilter] using this

/-- Hybrid-point telescoping quotient decomposition. -/
theorem pst13_quotient_decomposition
    (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F) (τ z : Fin n → F) :
    mle H f τ - mle H f z = ∑ k : Fin n, (τ k - z k) * pstQuot H f τ z k := by
  have ht := telescope H f τ z
  rw [pathPoint_full, pathPoint_zero] at ht
  rw [ht]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact mle_step H f τ z k

section Pairing

variable {G1 G2 GT : Type*}
variable [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
variable [Module F G1] [Module F G2]

/-- Pairing axioms used by the PST13 opening equation. -/
structure PSTPairing (e : G1 → G2 → GT) : Prop where
  bilin : ∀ (a b : F) (P : G1) (Q : G2), e (a • P) (b • Q) = e ((a * b) • P) Q
  left_add : ∀ (P Q : G1) (R : G2), e (P + Q) R = e P R * e Q R

lemma pairing_zero_left (e : G1 → G2 → GT) (he : PSTPairing (F := F) e) (R : G2) :
    e 0 R = 1 := by
  have h := he.left_add (0 : G1) 0 R
  simp only [zero_add] at h
  have h1 : e (0 : G1) R * 1 = e (0 : G1) R * e (0 : G1) R := by
    rw [mul_one, ← h]
  exact (mul_left_cancel h1).symm

lemma pairing_neg_left (e : G1 → G2 → GT) (he : PSTPairing (F := F) e) (P : G1) (R : G2) :
    e (-P) R = (e P R)⁻¹ := by
  have h := he.left_add (-P) P R
  have hz : e 0 R = 1 := pairing_zero_left e he R
  simp at h
  rw [hz] at h
  exact eq_inv_of_mul_eq_one_left h.symm

lemma pairing_sub_left (e : G1 → G2 → GT) (he : PSTPairing (F := F) e) (P Q : G1) (R : G2) :
    e (P - Q) R = e P R / e Q R := by
  rw [sub_eq_add_neg, he.left_add, pairing_neg_left e he, div_eq_mul_inv]

lemma pairing_sum_left (e : G1 → G2 → GT) (he : PSTPairing (F := F) e)
    {ι : Type*} (s : Finset ι) (P : ι → G1) (R : G2) :
    e (∑ i ∈ s, P i) R = ∏ i ∈ s, e (P i) R := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [pairing_zero_left e he]
  · intro a s ha ih
    simp [Finset.sum_insert ha, Finset.prod_insert ha, he.left_add, ih]

lemma pairing_scalar (e : G1 → G2 → GT) (he : PSTPairing (F := F) e)
    (a b : F) (P : G1) (Q : G2) :
    e ((a * b) • P) Q = e (a • P) (b • Q) :=
  (he.bilin a b P Q).symm

/-- Multi-pairing verification of the quotient decomposition. -/
theorem pst13_multipairing
    (e : G1 → G2 → GT) (he : PSTPairing (F := F) e)
    (H : Finset (Fin n → Bool)) (f : (Fin n → Bool) → F) (τ z : Fin n → F)
    (P1 : G1) (P2 : G2) :
    e ((mle H f τ - mle H f z) • P1) P2 =
      ∏ k : Fin n, e (pstQuot H f τ z k • P1) ((τ k - z k) • P2) := by
  have hdec := pst13_quotient_decomposition H f τ z
  have hsum :
      (mle H f τ - mle H f z) • P1 =
        ∑ k : Fin n, ((τ k - z k) * pstQuot H f τ z k) • P1 := by
    rw [hdec, Finset.sum_smul]
  rw [hsum, pairing_sum_left e he]
  refine Finset.prod_congr rfl ?_
  intro k _
  have hcomm : (τ k - z k) * pstQuot H f τ z k = pstQuot H f τ z k * (τ k - z k) := by ring
  rw [hcomm]
  exact pairing_scalar e he (pstQuot H f τ z k) (τ k - z k) P1 P2

/-- Batched random-linear aggregation of several quotient decompositions. -/
theorem pst13_batched_aggregation
    {κ : Type*} (s : Finset κ)
    (H : κ → Finset (Fin n → Bool)) (f : κ → (Fin n → Bool) → F)
    (γ : κ → F) (τ z : Fin n → F) :
    ∑ j ∈ s, γ j * (mle (H j) (f j) τ - mle (H j) (f j) z) =
      ∑ j ∈ s, ∑ k : Fin n, γ j * ((τ k - z k) * pstQuot (H j) (f j) τ z k) := by
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [pst13_quotient_decomposition, Finset.mul_sum]

end Pairing
