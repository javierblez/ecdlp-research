namespace BatchedCollisionMoments

/-- A bijection (permutation) on `Fin N`. -/
structure Bijection (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ i : Fin N, invFun (toFun i) = i
  right_inv : ∀ j : Fin N, toFun (invFun j) = j

namespace Bijection

def symm {N : Nat} (σ : Bijection N) : Bijection N where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

theorem symm_symm {N : Nat} (σ : Bijection N) : σ.symm.symm = σ := by
  cases σ
  rfl

theorem toFun_injective {N : Nat} (σ : Bijection N) {i j : Fin N}
    (h : σ.toFun i = σ.toFun j) : i = j := by
  have h1 := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at h1
  exact h1

end Bijection

/-- All elements of `Fin N` as a list `[0, 1, ..., N-1]`. -/
def finList : (N : Nat) → List (Fin N)
  | 0 => []
  | N + 1 => (finList N).map Fin.castSucc ++ [Fin.last N]

theorem mem_finList {N : Nat} (i : Fin N) : i ∈ finList N := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    unfold finList
    rcases Fin.lastCases (motive := fun x => x ∈ (finList N).map Fin.castSucc ++ [Fin.last N])
      (by simp) (fun j => by simp; exact Or.inl ⟨j, ih j, rfl⟩) i with h
    exact h

theorem nodup_finList (N : Nat) : (finList N).Nodup := by
  induction N with
  | zero => simp [finList]
  | succ N ih =>
    unfold finList
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact List.Pairwise.map Fin.castSucc (fun a b hne heq => hne (Fin.castSucc_inj.mp heq)) ih
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx
      simp only [List.mem_singleton] at hy
      rcases hx with ⟨a, _, rfl⟩
      rw [hy] at hxy
      have hv : a.val = N := congrArg Fin.val hxy
      omega

/-- Sum of `f` over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih]
    omega

theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

theorem listSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [listSum, ih]
    omega

theorem listSum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    listSum l1 (fun a => listSum l2 (fun b => f a b)) =
      listSum l2 (fun b => listSum l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    induction l2 with
    | nil => rfl
    | cons b bs ih2 => simp only [listSum, Nat.zero_add]; exact ih2
  | cons a as ih1 =>
    simp only [listSum]
    rw [ih1, ← listSum_add]

theorem listSum_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Nat) :
    listSum l1 f = listSum l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listSum, ih]
  | swap x y l => simp [listSum]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-- Bijection reindexing of a sum over `finList N`. -/
theorem listSum_bijection {N : Nat} (σ : Bijection N) (f : Fin N → Nat) :
    listSum (finList N) (fun i => f (σ.toFun i)) = listSum (finList N) f := by
  rw [← listSum_map]
  apply listSum_perm
  have hnd1 : ((finList N).map σ.toFun).Nodup :=
    List.Pairwise.map σ.toFun (fun _ _ hne heq => hne (σ.toFun_injective heq)) (nodup_finList N)
  have hnd2 : (finList N).Nodup := nodup_finList N
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun y => by
    constructor
    · intro _; exact mem_finList y
    · intro _
      rw [List.mem_map]
      exact ⟨σ.invFun y, mem_finList (σ.invFun y), σ.right_inv y⟩)

/-- Indicator of an ordered distinct equal-label pair in the same batch. -/
def pairInd {N : Nat} (batch label : Fin N → Nat) (σ : Bijection N) (i j : Fin N) : Nat :=
  if i ≠ j ∧ batch (σ.toFun i) = batch (σ.toFun j) ∧ label i = label j then 1 else 0

/-- Twice the within-batch equal-label pair count `2 * W(σ)` over ordered distinct pairs. -/
def twoW {N : Nat} (batch label : Fin N → Nat) (σ : Bijection N) : Nat :=
  listSum (finList N) (fun i => listSum (finList N) (fun j => pairInd batch label σ i j))

/-- Unordered within-batch equal-label pair count `W(σ)` over `i < j`. -/
def W {N : Nat} (batch label : Fin N → Nat) (σ : Bijection N) : Nat :=
  listSum (finList N) (fun i =>
    listSum (finList N) (fun j =>
      if i.val < j.val ∧ batch (σ.toFun i) = batch (σ.toFun j) ∧ label i = label j then 1 else 0))

theorem twoW_eq_two_mul_W {N : Nat} (batch label : Fin N → Nat) (σ : Bijection N) :
    twoW batch label σ = 2 * W batch label σ := by
  unfold twoW W
  have hsplit : ∀ i j : Fin N,
      pairInd batch label σ i j =
        (if i.val < j.val ∧ batch (σ.toFun i) = batch (σ.toFun j) ∧ label i = label j then 1 else 0) +
        (if j.val < i.val ∧ batch (σ.toFun j) = batch (σ.toFun i) ∧ label j = label i then 1 else 0) := by
    intro i j
    unfold pairInd
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun h => by subst h; omega
      have hgt : ¬ (j.val < i.val) := by omega
      simp [hne, hlt, hgt]
    · by_cases hgt : j.val < i.val
      · have hne : i ≠ j := fun h => by subst h; omega
        simp only [hlt, hgt, true_and, false_and, ↓reduceIte, Nat.zero_add]
        by_cases hb : batch (σ.toFun i) = batch (σ.toFun j)
        · by_cases hl : label i = label j
          · simp [hne, hb, hl]
          · have hls : label j ≠ label i := fun h => hl h.symm
            simp [hne, hb, hl, hls]
        · have hbs : batch (σ.toFun j) ≠ batch (σ.toFun i) := fun h => hb h.symm
          simp [hne, hb, hbs]
      · have heq : i = j := Fin.ext (by omega)
        simp [heq]
  have h1 : listSum (finList N) (fun i => listSum (finList N) (fun j => pairInd batch label σ i j)) =
      listSum (finList N) (fun i =>
        listSum (finList N) (fun j =>
          (if i.val < j.val ∧ batch (σ.toFun i) = batch (σ.toFun j) ∧ label i = label j then 1 else 0) +
          (if j.val < i.val ∧ batch (σ.toFun j) = batch (σ.toFun i) ∧ label j = label i then 1 else 0))) := by
    apply listSum_congr
    intro i _
    apply listSum_congr
    intro j _
    exact hsplit i j
  rw [h1]
  have h2 : ∀ i : Fin N,
      listSum (finList N) (fun j =>
        (if i.val < j.val ∧ batch (σ.toFun i) = batch (σ.toFun j) ∧ label i = label j then 1 else 0) +
        (if j.val < i.val ∧ batch (σ.toFun j) = batch (σ.toFun i) ∧ label j = label i then 1 else 0)) =
      listSum (finList N) (fun j =>
        if i.val < j.val ∧ batch (σ.toFun i) = batch (σ.toFun j) ∧ label i = label j then 1 else 0) +
      listSum (finList N) (fun j =>
        if j.val < i.val ∧ batch (σ.toFun j) = batch (σ.toFun i) ∧ label j = label i then 1 else 0) :=
    fun i => listSum_add (finList N) _ _
  rw [listSum_congr (fun i _ => h2 i), listSum_add]
  rw [listSum_swap (finList N) (finList N)
    (fun i j => if j.val < i.val ∧ batch (σ.toFun j) = batch (σ.toFun i) ∧ label j = label i then 1 else 0)]
  omega

/-- Theorem 3 (Pointwise and Full-Distribution Transpose Invariance):
    For every `N`, every batch assignment `batch`, every label assignment `label`, and every
    permutation `σ ∈ S_N`, swapping `batch` and `label` while replacing `σ` by `σ⁻¹` leaves
    `W` identically invariant: `W batch label σ = W label batch σ.symm`.
    Since `σ ↦ σ.symm` is an involution on `S_N`, the full distribution of `W` is transpose-invariant. -/
theorem transpose_invariance_twoW {N : Nat} (batch label : Fin N → Nat) (σ : Bijection N) :
    twoW batch label σ = twoW label batch σ.symm := by
  unfold twoW
  have h1 := listSum_bijection σ (fun u => listSum (finList N) (fun v => pairInd label batch σ.symm u v))
  rw [← h1]
  apply listSum_congr
  intro i _
  have h2 := listSum_bijection σ (fun v => pairInd label batch σ.symm (σ.toFun i) v)
  rw [← h2]
  apply listSum_congr
  intro j _
  unfold pairInd Bijection.symm
  simp only [σ.left_inv]
  have hne : (i ≠ j) ↔ (σ.toFun i ≠ σ.toFun j) :=
    ⟨fun h heq => h (σ.toFun_injective heq), fun h heq => h (congrArg σ.toFun heq)⟩
  by_cases hij : i = j
  · subst hij; simp
  · have hsij : σ.toFun i ≠ σ.toFun j := hne.mp hij
    simp only [hij, hsij, ne_eq, not_false_eq_true, true_and]
    by_cases hb : batch (σ.toFun i) = batch (σ.toFun j)
    · by_cases hl : label i = label j
      · simp [hb, hl]
      · simp [hb, hl]
    · simp [hb]

theorem transpose_invariance_W {N : Nat} (batch label : Fin N → Nat) (σ : Bijection N) :
    W batch label σ = W label batch σ.symm := by
  have h1 := twoW_eq_two_mul_W batch label σ
  have h2 := twoW_eq_two_mul_W label batch σ.symm
  have h3 := transpose_invariance_twoW batch label σ
  omega

/-- Exact falling factorials `(x)_k = x(x-1)...(x-k+1)`. -/
def fall2 (x : Nat) : Nat := x * (x - 1)
def fall3 (x : Nat) : Nat := x * (x - 1) * (x - 2)
def fall4 (x : Nat) : Nat := x * (x - 1) * (x - 2) * (x - 3)
def choose2 (x : Nat) : Nat := x * (x - 1) / 2
def choose3 (x : Nat) : Nat := x * (x - 1) * (x - 2) / 6

/-- Profile sums for a partition `p = [p_1, ..., p_k]`. -/
def sumFall2 (p : List Nat) : Nat := listSum p fall2
def sumFall3 (p : List Nat) : Nat := listSum p fall3
def sumFall4 (p : List Nat) : Nat := listSum p fall4
def sumChoose2 (p : List Nat) : Nat := listSum p choose2

/-- Number of equal-label edges `I(c) = ∑ C(c_a, 2)`. -/
def edgeCount (c : List Nat) : Nat := sumChoose2 c

/-- Number of unordered pairs of distinct edges sharing one vertex: `J(c) = 3 ∑ C(c_a, 3)`. -/
def starPairCount (c : List Nat) : Nat := 3 * listSum c choose3

/-- Ordered disjoint-pair count `num22(p) = ∑ (p_j)_4 + ∑_{j ≠ k} (p_j)_2 (p_k)_2`. -/
def num22 (p : List Nat) : Nat :=
  sumFall4 p + (sumFall2 p * sumFall2 p - listSum p (fun x => fall2 x * fall2 x))

theorem two_dvd_fall2 (x : Nat) : 2 ∣ fall2 x := by
  unfold fall2
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · refine ⟨(x / 2) * (x - 1), ?_⟩
    have hx : 2 * (x / 2) = x := by omega
    rw [← Nat.mul_assoc, hx]
  · refine ⟨x * ((x - 1) / 2), ?_⟩
    have hx : 2 * ((x - 1) / 2) = x - 1 := by omega
    rw [Nat.mul_left_comm, hx]

theorem two_mul_choose2 (x : Nat) : 2 * choose2 x = fall2 x :=
  Nat.mul_div_cancel' (two_dvd_fall2 x)

theorem six_dvd_fall3 (x : Nat) : 6 ∣ fall3 x := by
  unfold fall3
  have h2 : 2 ∣ x * (x - 1) * (x - 2) := by
    rcases two_dvd_fall2 x with ⟨k, hk⟩
    exact ⟨k * (x - 2), by unfold fall2 at hk; rw [hk, Nat.mul_assoc]⟩
  have h3 : 3 ∣ x * (x - 1) * (x - 2) := by
    have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2'
    · refine ⟨(x / 3) * (x - 1) * (x - 2), ?_⟩
      have hx : 3 * (x / 3) = x := by omega
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, hx]
    · refine ⟨x * ((x - 1) / 3) * (x - 2), ?_⟩
      have hx : 3 * ((x - 1) / 3) = x - 1 := by omega
      rw [← Nat.mul_assoc, Nat.mul_left_comm 3 x, hx]
    · refine ⟨x * (x - 1) * ((x - 2) / 3), ?_⟩
      have hx : 3 * ((x - 2) / 3) = x - 2 := by omega
      rw [Nat.mul_left_comm 3 (x * (x - 1)), hx]
  rcases h2 with ⟨a, ha⟩
  rcases h3 with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

theorem six_mul_choose3 (x : Nat) : 6 * choose3 x = fall3 x :=
  Nat.mul_div_cancel' (six_dvd_fall3 x)

theorem two_mul_edgeCount (c : List Nat) : 2 * edgeCount c = sumFall2 c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    unfold edgeCount sumChoose2 sumFall2 listSum
    have hx := two_mul_choose2 x
    change 2 * (choose2 x + edgeCount xs) = fall2 x + sumFall2 xs
    omega

theorem two_mul_starPairCount (c : List Nat) : 2 * starPairCount c = sumFall3 c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    unfold starPairCount sumFall3 listSum
    have hx := six_mul_choose3 x
    change 2 * (3 * (choose3 x + listSum xs choose3)) = fall3 x + sumFall3 xs
    have ih' : 2 * (3 * listSum xs choose3) = sumFall3 xs := ih
    omega

/-- Key single-profile identity: `(x)_2^2 = (x)_4 + 4*(x)_3 + 2*(x)_2`. -/
theorem fall2_sq_eq (x : Nat) :
    fall2 x * fall2 x = fall4 x + 4 * fall3 x + 2 * fall2 x := by
  unfold fall2 fall3 fall4
  rcases x with _ | _ | _ | k
  · decide
  · decide
  · decide
  · have h1 : k + 3 - 1 = k + 2 := by omega
    have h2 : k + 3 - 2 = k + 1 := by omega
    have h3 : k + 3 - 3 = k := by omega
    rw [h1, h2, h3]
    grind

theorem sumFall2_sq_ge_sum_sq (p : List Nat) :
    listSum p (fun x => fall2 x * fall2 x) ≤ sumFall2 p * sumFall2 p := by
  induction p with
  | nil => simp [listSum, sumFall2]
  | cons x xs ih =>
    unfold sumFall2 listSum
    change fall2 x * fall2 x + listSum xs (fun y => fall2 y * fall2 y) ≤
      (fall2 x + sumFall2 xs) * (fall2 x + sumFall2 xs)
    have hmul : (fall2 x + sumFall2 xs) * (fall2 x + sumFall2 xs) =
        fall2 x * fall2 x + 2 * (fall2 x * sumFall2 xs) + sumFall2 xs * sumFall2 xs := by
      grind
    omega

/-- Exact identity relating disjoint edge pairs `K = C(I, 2) - J` to `num22`:
    `8 * C(I(c), 2) = num22(c) + 8 * J(c)`, hence `8 * (C(I(c), 2) - J(c)) = num22(c)`. -/
theorem eight_mul_disjPairs_eq_num22 (c : List Nat) :
    8 * choose2 (edgeCount c) = num22 c + 8 * starPairCount c := by
  have hI : 2 * edgeCount c = sumFall2 c := two_mul_edgeCount c
  have hJ : 2 * starPairCount c = sumFall3 c := two_mul_starPairCount c
  have hsum : listSum c (fun x => fall2 x * fall2 x) =
      sumFall4 c + 4 * sumFall3 c + 2 * sumFall2 c := by
    induction c with
    | nil => rfl
    | cons x xs ih =>
      unfold sumFall4 sumFall3 sumFall2 listSum
      have hx := fall2_sq_eq x
      change fall2 x * fall2 x + listSum xs (fun y => fall2 y * fall2 y) =
        (fall4 x + sumFall4 xs) + 4 * (fall3 x + sumFall3 xs) + 2 * (fall2 x + sumFall2 xs)
      have ih' : listSum xs (fun y => fall2 y * fall2 y) =
        sumFall4 xs + 4 * sumFall3 xs + 2 * sumFall2 xs := ih (two_mul_edgeCount xs) (two_mul_starPairCount xs)
      omega
  have hge := sumFall2_sq_ge_sum_sq c
  have h2c : 2 * choose2 (edgeCount c) = edgeCount c * (edgeCount c - 1) := two_mul_choose2 (edgeCount c)
  have h8c : 8 * choose2 (edgeCount c) + 2 * sumFall2 c = sumFall2 c * sumFall2 c := by
    cases hE : edgeCount c with
    | zero =>
      rw [hE] at hI h2c
      have hsf : sumFall2 c = 0 := by omega
      rw [hsf]; omega
    | succ k =>
      rw [hE] at hI h2c
      have hsub : k + 1 - 1 = k := by omega
      have h2c' : 2 * choose2 (k + 1) = (k + 1) * k := by
        simpa [hsub] using h2c
      have hsq : sumFall2 c * sumFall2 c = 4 * ((k + 1) * k) + 4 * (k + 1) := by
        have hsf : sumFall2 c = 2 * (k + 1) := by omega
        rw [hsf]; grind
      omega
  unfold num22
  omega

/-- Disjoint edge-pair count `K(c) = C(I(c), 2) - J(c)`. -/
def disjPairCount (c : List Nat) : Nat :=
  choose2 (edgeCount c) - starPairCount c

theorem eight_mul_disjPairCount (c : List Nat) :
    8 * disjPairCount c = num22 c := by
  have h := eight_mul_disjPairs_eq_num22 c
  unfold disjPairCount
  omega

/-- Theorem 1 (Exact First-Moment Numerator Identity and Transpose Symmetry):
    The exact first-moment numerator `E[W] * C(N, 2) = (∑ C(b_j, 2)) * (∑ C(c_a, 2))`
    satisfies `4 * (sumChoose2 b * sumChoose2 c) = sumFall2 b * sumFall2 c` and is
    manifestly symmetric under swapping `b` and `c`. -/
theorem first_moment_numerator_identity (b c : List Nat) :
    4 * (sumChoose2 b * edgeCount c) = sumFall2 b * sumFall2 c ∧
      sumChoose2 b * edgeCount c = sumChoose2 c * edgeCount b := by
  have hb := two_mul_edgeCount b
  have hc := two_mul_edgeCount c
  unfold edgeCount at hb hc ⊢
  constructor
  · have h1 : (2 * sumChoose2 b) * (2 * sumChoose2 c) = 4 * (sumChoose2 b * sumChoose2 c) := by grind
    rw [← h1, hb, hc]
  · exact Nat.mul_comm _ _

/-- Theorem 2 (Exact Second-Moment Decomposition and Transpose Symmetry):
    With `E[W^2] = I * p_2 + 2 * J * p_3 + 2 * K * p_{22}`, the three numerator terms
    satisfy exact symmetric identities:
    (1) identical-edge term: `2 * (I(c) * sumFall2 b) = sumFall2 c * sumFall2 b`,
    (2) adjacent 3-vertex star term: `2 * J(c) * sumFall3 b = sumFall3 c * sumFall3 b`,
    (3) disjoint 4-vertex term: `4 * (2 * K(c) * num22 b) = num22 c * num22 b`.
    Hence all three second-moment components are individually transpose-invariant in `(b, c)`. -/
theorem second_moment_decomposition_symmetric (b c : List Nat) :
    (2 * (edgeCount c * sumFall2 b) = sumFall2 c * sumFall2 b) ∧
      (2 * starPairCount c * sumFall3 b = sumFall3 c * sumFall3 b) ∧
      (4 * (2 * disjPairCount c * num22 b) = num22 c * num22 b) ∧
      (edgeCount c * sumFall2 b = edgeCount b * sumFall2 c) ∧
      (starPairCount c * sumFall3 b = starPairCount b * sumFall3 c) ∧
      (disjPairCount c * num22 b = disjPairCount b * num22 c) := by
  have hIc := two_mul_edgeCount c
  have hIb := two_mul_edgeCount b
  have hJc := two_mul_starPairCount c
  have hJb := two_mul_starPairCount b
  have hKc := eight_mul_disjPairCount c
  have hKb := eight_mul_disjPairCount b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 2 * (edgeCount c * sumFall2 b) = (2 * edgeCount c) * sumFall2 b := by grind
    rw [h1, hIc]
  · rw [hJc]
  · have h1 : 4 * (2 * disjPairCount c * num22 b) = (8 * disjPairCount c) * num22 b := by grind
    rw [h1, hKc]
  · have h1 : 2 * (edgeCount c * sumFall2 b) = 2 * (edgeCount b * sumFall2 c) := by
      have hl : 2 * (edgeCount c * sumFall2 b) = (2 * edgeCount c) * sumFall2 b := by grind
      have hr : 2 * (edgeCount b * sumFall2 c) = (2 * edgeCount b) * sumFall2 c := by grind
      rw [hl, hr, hIc, hIb, Nat.mul_comm]
    omega
  · have h1 : 2 * (starPairCount c * sumFall3 b) = 2 * (starPairCount b * sumFall3 c) := by
      have hl : 2 * (starPairCount c * sumFall3 b) = (2 * starPairCount c) * sumFall3 b := by grind
      have hr : 2 * (starPairCount b * sumFall3 c) = (2 * starPairCount b) * sumFall3 c := by grind
      rw [hl, hr, hJc, hJb, Nat.mul_comm]
    omega
  · have h1 : 8 * (disjPairCount c * num22 b) = 8 * (disjPairCount b * num22 c) := by
      have hl : 8 * (disjPairCount c * num22 b) = (8 * disjPairCount c) * num22 b := by grind
      have hr : 8 * (disjPairCount b * num22 c) = (8 * disjPairCount b) * num22 c := by grind
      rw [hl, hr, hKc, hKb, Nat.mul_comm]
    omega

/-- Theorem 4 (Kernel-checked 60-allocation counterexample from S-00589 / S-00600):
    For `N = 6`, batch sizes `b = [3, 2, 1]`, and label multiplicities `c = [3, 2, 1]`,
    we enumerate all 60 distinct multiset allocations of `{0,0,0,1,1,2}` into batches
    `(0,1,2)`, `(3,4)`, `(5)` and verify by exact kernel reduction that:
    - `count = 60`, `∑ W = 64` (`E[W] = 16/15`), `∑ W^2 = 106` (`E[W^2] = 53/30`),
    - `Var(W) = 283/450` (exact integer check `450 * (60 * 106 - 64^2) = 283 * 60^2`),
    - matches the closed-form formula (`I=4, J=3, K=3, num2=8, num3=6, num22=12`),
    - strictly departs from independent-pair variance `176/225 = 352/450` (`283 < 352`). -/
def multisetWords : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, 0, 0, 0 => [[]]
  | 0, _, _, _ => []
  | fuel + 1, n0, n1, n2 =>
    let r0 := match n0 with | 0 => [] | k + 1 => (multisetWords fuel k n1 n2).map (0 :: ·)
    let r1 := match n1 with | 0 => [] | k + 1 => (multisetWords fuel n0 k n2).map (1 :: ·)
    let r2 := match n2 with | 0 => [] | k + 1 => (multisetWords fuel n0 n1 k).map (2 :: ·)
    r0 ++ r1 ++ r2

/-- Exact within-batch equal-label pair count `W` for a 6-element word under batches `(3, 2, 1)`:
    batch 1 = positions `(0, 1, 2)`, batch 2 = positions `(3, 4)`, batch 3 = position `(5)`. -/
def wordW321 : List Nat → Nat
  | [x0, x1, x2, x3, x4, _] =>
    (if x0 = x1 then 1 else 0) +
    (if x0 = x2 then 1 else 0) +
    (if x1 = x2 then 1 else 0) +
    (if x3 = x4 then 1 else 0)
  | _ => 0

def allocs60 : List (List Nat) := multisetWords 6 3 2 1

theorem counterexample_60_allocations :
    allocs60.length = 60 ∧
      listSum allocs60 wordW321 = 64 ∧
      listSum allocs60 (fun w => wordW321 w * wordW321 w) = 106 ∧
      450 * (60 * 106 - 64 * 64) = 283 * (60 * 60) ∧
      edgeCount [3, 2, 1] = 4 ∧
      starPairCount [3, 2, 1] = 3 ∧
      disjPairCount [3, 2, 1] = 3 ∧
      sumFall2 [3, 2, 1] = 8 ∧
      sumFall3 [3, 2, 1] = 6 ∧
      num22 [3, 2, 1] = 24 ∧
      -- Closed-form E[W] = I * num2 / (N)_2 = 32/30 = 16/15
      60 * (edgeCount [3, 2, 1] * sumFall2 [3, 2, 1]) = 64 * fall2 6 ∧
      -- Closed-form E[W^2] = I*p2 + 2*J*p3 + 2*K*p22 = 53/30
      60 * (edgeCount [3, 2, 1] * sumFall2 [3, 2, 1] * 12 +
            2 * starPairCount [3, 2, 1] * sumFall3 [3, 2, 1] * 3 +
            2 * disjPairCount [3, 2, 1] * num22 [3, 2, 1]) = 106 * fall4 6 ∧
      -- Strict departure from independent-pair variance I*p2*(1-p2) = 4*(4/15)*(11/15) = 352/450
      283 < 352 := by
  decide

end BatchedCollisionMoments
