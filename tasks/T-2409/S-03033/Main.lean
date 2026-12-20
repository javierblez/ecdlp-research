import Mathlib

/-!
# T-2409: cost-sensitive heavy-atom ordering and adaptive residual bound

m independent known atoms with masses `p i ≥ 0` (`Σ p i < 1`) and checking costs `w i > 0`.
For a checking order `l` (a list of atoms), the exact expected work including all failed-check
costs is `expWorkList p w l C = w a₁ + (1-p a₁)(w a₂ + (1-p a₂)(… + (1-p a_m) C))`, where
`C` is the residual tail cost. We prove: the adjacent-swap exchange formula, optimality of
decreasing `p i / w i` order, the finite path-mixture lower bound for adaptive checking,
the residual lower bound `≥ (∏ (1-p i)) C ≥ (1 - Σ p i) C`, and the unit-cost specialization.
-/

open Finset

namespace HeavyAtom

variable {m : ℕ}

/-- Exact expected work of checking the atoms in the order `l`, then paying residual `C`. -/
noncomputable def expWorkList (p w : Fin m → ℚ) : List (Fin m) → ℚ → ℚ
  | [], C => C
  | a :: t, C => w a + (1 - p a) * expWorkList p w t C

lemma expWorkList_append (p w : Fin m → ℚ) (pre suf : List (Fin m)) (C : ℚ) :
    expWorkList p w (pre ++ suf) C = expWorkList p w pre (expWorkList p w suf C) := by
  induction pre with
  | nil => simp [expWorkList]
  | cons a t ih => simp [expWorkList, ih]

/-- Prefix product of survival probabilities. -/
noncomputable def prefProd (p : Fin m → ℚ) (pre : List (Fin m)) : ℚ :=
  (pre.map (fun a => 1 - p a)).prod

lemma prefProd_cons (p : Fin m → ℚ) (a : Fin m) (t : List (Fin m)) :
    prefProd p (a :: t) = (1 - p a) * prefProd p t := by
  simp [prefProd]

lemma prefProd_nonneg (p : Fin m → ℚ) (hp1 : ∀ i, p i ≤ 1) (pre : List (Fin m)) :
    0 ≤ prefProd p pre := by
  induction pre with
  | nil => simp [prefProd]
  | cons a t ih =>
      rw [prefProd_cons]
      exact mul_nonneg (by linarith [hp1 a]) ih

/-- **Adjacent-swap exchange formula**: swapping two adjacent atoms `i, j` changes the expected
work by `prefProd(pre) * (p j * w i - p i * w j)`. -/
theorem swap_adj (p w : Fin m → ℚ) (pre suf : List (Fin m)) (i j : Fin m) (C : ℚ) :
    expWorkList p w (pre ++ i :: j :: suf) C - expWorkList p w (pre ++ j :: i :: suf) C =
      prefProd p pre * (p j * w i - p i * w j) := by
  induction pre with
  | nil =>
      simp [expWorkList, prefProd]
      ring
  | cons a t ih =>
      have h1 : (a :: t) ++ i :: j :: suf = a :: (t ++ i :: j :: suf) := rfl
      have h2 : (a :: t) ++ j :: i :: suf = a :: (t ++ j :: i :: suf) := rfl
      rw [h1, h2, expWorkList, expWorkList]
      have := ih
      rw [prefProd_cons]
      calc w a + (1 - p a) * expWorkList p w (t ++ i :: j :: suf) C -
            (w a + (1 - p a) * expWorkList p w (t ++ j :: i :: suf) C)
          = (1 - p a) * (expWorkList p w (t ++ i :: j :: suf) C -
              expWorkList p w (t ++ j :: i :: suf) C) := by ring
        _ = (1 - p a) * (prefProd p t * (p j * w i - p i * w j)) := by rw [this]
        _ = (1 - p a) * prefProd p t * (p j * w i - p i * w j) := by ring

/-- Swapping an adjacent inverted pair (ratio `p i / w i < p j / w j`) strictly decreases work. -/
theorem swap_improves (p w : Fin m → ℚ) (pre suf : List (Fin m)) (i j : Fin m) (C : ℚ)
    (hp1 : ∀ a, p a ≤ 1) (hpre : 0 < prefProd p pre)
    (hij : p i * w j < p j * w i) :
    expWorkList p w (pre ++ j :: i :: suf) C < expWorkList p w (pre ++ i :: j :: suf) C := by
  have h := swap_adj p w pre suf i j C
  have hpos : 0 < prefProd p pre * (p j * w i - p i * w j) :=
    mul_pos hpre (by linarith)
  linarith

/-- **Bubble-to-front lemma**: if every atom in `pre` has ratio at most that of `k`, moving `k`
to the front cannot increase the expected work. -/
theorem bubble_to_front (p w : Fin m → ℚ) (pre suf : List (Fin m)) (k : Fin m) (C : ℚ)
    (hp1 : ∀ a, p a ≤ 1)
    (h : ∀ b ∈ pre, p b * w k ≤ p k * w b) :
    expWorkList p w (k :: pre ++ suf) C ≤ expWorkList p w (pre ++ k :: suf) C := by
  induction pre with
  | nil => simp [expWorkList]
  | cons b t ih =>
      have hb : p b * w k ≤ p k * w b := h b (by simp)
      have ht : ∀ c ∈ t, p c * w k ≤ p k * w c := fun c hc => h c (by simp [hc])
      have ih' := ih ht
      have hb1 : 0 ≤ 1 - p b := by linarith [hp1 b]
      have hL : expWorkList p w ((b :: t) ++ k :: suf) C =
          w b + (1 - p b) * expWorkList p w (t ++ k :: suf) C := by
        simp only [List.cons_append, expWorkList]
      have hR : expWorkList p w (k :: (b :: t) ++ suf) C =
          w k + (1 - p k) * expWorkList p w ((b :: t) ++ suf) C := by
        simp only [List.cons_append, expWorkList]
      have hbR : expWorkList p w ((b :: t) ++ suf) C =
          w b + (1 - p b) * expWorkList p w (t ++ suf) C := by
        simp only [List.cons_append, expWorkList]
      have hk : expWorkList p w (k :: t ++ suf) C =
          w k + (1 - p k) * expWorkList p w (t ++ suf) C := by
        simp only [List.cons_append, expWorkList]
      have htk : expWorkList p w (t ++ k :: suf) C =
          expWorkList p w t (expWorkList p w (k :: suf) C) :=
        expWorkList_append p w t (k :: suf) C
      have hks : expWorkList p w (k :: suf) C = w k + (1 - p k) * expWorkList p w suf C := by
        simp only [expWorkList]
      have hY : expWorkList p w (t ++ suf) C = expWorkList p w t (expWorkList p w suf C) :=
        expWorkList_append p w t suf C
      rw [hL, hR, hbR, htk, hks, hY]
      have ih'' : w k + (1 - p k) * expWorkList p w t (expWorkList p w suf C) ≤
          expWorkList p w t (w k + (1 - p k) * expWorkList p w suf C) := by
        have h1 := ih'
        rw [hk, hY, htk, hks] at h1
        exact h1
      have hmono := mul_le_mul_of_nonneg_left ih'' hb1
      nlinarith [hmono, hb]


lemma perm_append_mem_front {α : Type*} : ∀ (pre : List α) (k : α) (suf : List α),
    (pre ++ k :: suf).Perm (k :: pre ++ suf)
  | [], _, _ => List.Perm.refl _
  | b :: pre, k, suf => by
      have ih := perm_append_mem_front pre k suf
      have h1 : (b :: pre ++ k :: suf).Perm (b :: k :: pre ++ suf) := List.Perm.cons b ih
      have h2 : (b :: k :: pre ++ suf).Perm (k :: b :: pre ++ suf) :=
        List.Perm.swap k b (pre ++ suf)
      exact h1.trans h2

lemma exists_split_mem {α : Type*} : ∀ (t : List α) (k : α), k ∈ t →
    ∃ pre suf, t = pre ++ k :: suf
  | [], _, h => by simp at h
  | a :: t, k, h => by
      rcases List.mem_cons.mp h with rfl | hk
      · exact ⟨[], t, rfl⟩
      · obtain ⟨pre, suf, ht⟩ := exists_split_mem t k hk
        exact ⟨a :: pre, suf, by rw [ht]; rfl⟩

lemma exists_split_of_perm {α : Type*} {k : α} {rest l' : List α}
    (h : (k :: rest).Perm l') : ∃ pre suf, l' = pre ++ k :: suf ∧ rest.Perm (pre ++ suf) := by
  induction l' with
  | nil => simp at h
  | cons a t ih =>
      by_cases hak : a = k
      · subst hak
        exact ⟨[], t, rfl, (List.perm_cons a).mp h⟩
      · have hk : k ∈ t := by
          have hmem : k ∈ a :: t := h.symm.mem_iff.mpr (by simp)
          rcases List.mem_cons.mp hmem with h' | h'
          · exact absurd h'.symm hak
          · exact h'
        obtain ⟨pre', suf', ht⟩ := exists_split_mem t k hk
        subst ht
        have h2 : (a :: (pre' ++ k :: suf')).Perm (k :: (a :: pre' ++ suf')) := by
          have h1 : (pre' ++ k :: suf').Perm (k :: pre' ++ suf') :=
            perm_append_mem_front pre' k suf'
          have ha : (a :: (pre' ++ k :: suf')).Perm (a :: (k :: pre' ++ suf')) :=
            List.Perm.cons a h1
          exact ha.trans (List.Perm.swap k a (pre' ++ suf'))
        have h3 : rest.Perm (a :: pre' ++ suf') := (List.perm_cons k).mp (h.trans h2)
        exact ⟨a :: pre', suf', rfl, h3⟩

/-- A checking order is `Good` if every earlier atom has ratio at least every later atom:
`p b * w a ≤ p a * w b` for `a` before `b`. -/
def Good (p w : Fin m → ℚ) (l : List (Fin m)) : Prop :=
  l.Pairwise (fun a b => p b * w a ≤ p a * w b)

/-- **Optimality of decreasing `p i / w i` order**: any good (sorted) order minimises the exact
expected work over all permutations of the atoms. -/
theorem good_optimal (p w : Fin m → ℚ) (C : ℚ) (hp1 : ∀ i, p i ≤ 1)
    (l l' : List (Fin m)) (hgood : Good p w l) (hperm : l.Perm l') :
    expWorkList p w l C ≤ expWorkList p w l' C := by
  induction l generalizing l' with
  | nil =>
      have hnil : l' = [] := hperm.symm.eq_nil
      subst hnil
      simp [expWorkList]
  | cons k rest ih =>
      have hkmax : ∀ b ∈ k :: rest, p b * w k ≤ p k * w b := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_refl _
        · exact (List.pairwise_cons.mp hgood).1 b hb
      have hrest : Good p w rest := (List.pairwise_cons.mp hgood).2
      obtain ⟨pre, suf, rfl, hperm'⟩ := exists_split_of_perm hperm
      have hbub := bubble_to_front p w pre suf k C hp1
        (fun b hb => hkmax b (hperm.mem_iff.mpr (by simp [hb])))
      have hih : expWorkList p w rest C ≤ expWorkList p w (pre ++ suf) C :=
        ih (pre ++ suf) hrest hperm'
      have hk1 : expWorkList p w (k :: rest) C =
          w k + (1 - p k) * expWorkList p w rest C := rfl
      have hk2 : expWorkList p w (k :: pre ++ suf) C =
          w k + (1 - p k) * expWorkList p w (pre ++ suf) C := rfl
      have hmono : (1 - p k) * expWorkList p w rest C ≤
          (1 - p k) * expWorkList p w (pre ++ suf) C :=
        mul_le_mul_of_nonneg_left hih (by linarith [hp1 k])
      rw [hk1]
      calc w k + (1 - p k) * expWorkList p w rest C
          ≤ w k + (1 - p k) * expWorkList p w (pre ++ suf) C := by linarith [hmono]
        _ = expWorkList p w (k :: pre ++ suf) C := hk2.symm
        _ ≤ expWorkList p w (pre ++ k :: suf) C := hbub

/-- **Finite path-mixture lower bound for adaptive checking**: any randomized adaptive strategy
is a probability mixture over checking paths, and its expected work is at least that of the
best fixed order. -/
theorem adaptive_mixture_lower_bound (p w : Fin m → ℚ) (C : ℚ) (hp1 : ∀ i, p i ≤ 1)
    (lbest : List (Fin m)) (hbest : Good p w lbest)
    {ι : Type*} [Fintype ι] (q : ι → ℚ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (path : ι → List (Fin m)) (hperm : ∀ i, lbest.Perm (path i)) :
    expWorkList p w lbest C ≤ ∑ i, q i * expWorkList p w (path i) C := by
  calc expWorkList p w lbest C = (∑ i, q i) * expWorkList p w lbest C := by rw [hq1, one_mul]
    _ = ∑ i, q i * expWorkList p w lbest C := by rw [Finset.sum_mul]
    _ ≤ ∑ i, q i * expWorkList p w (path i) C := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (good_optimal p w C hp1 lbest (path i) hbest (hperm i)) (hq0 i)

/-- **Residual lower bound**: the expected work of any order is at least the survival
probability of all atoms times the residual cost. -/
theorem residual_bound (p w : Fin m → ℚ) (C : ℚ) (hp1 : ∀ i, p i ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) (hC : 0 ≤ C) (l : List (Fin m)) :
    prefProd p l * C ≤ expWorkList p w l C := by
  induction l with
  | nil => simp [expWorkList, prefProd]
  | cons a t ih =>
      rw [prefProd_cons, expWorkList]
      have h1 : (1 - p a) * (prefProd p t * C) ≤ (1 - p a) * expWorkList p w t C :=
        mul_le_mul_of_nonneg_left ih (by linarith [hp1 a])
      nlinarith [h1, hw0 a]

/-- Union bound: `∏ (1 - p i) ≥ 1 - Σ p i` for masses in `[0,1]`. -/
theorem prefProd_ge_one_sub_sum (p : Fin m → ℚ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (l : List (Fin m)) :
    1 - (l.map p).sum ≤ prefProd p l := by
  induction l with
  | nil => simp [prefProd]
  | cons a t ih =>
      rw [prefProd_cons]
      simp only [List.map_cons, List.sum_cons]
      have hS : 0 ≤ (t.map p).sum := by
        clear ih
        induction t with
        | nil => simp
        | cons b u ihu => simp only [List.map_cons, List.sum_cons]; linarith [hp0 b, ihu]
      have h1 : (1 - p a) * (1 - (t.map p).sum) ≤ (1 - p a) * prefProd p t :=
        mul_le_mul_of_nonneg_left ih (by linarith [hp1 a])
      nlinarith [h1, hp0 a, hp1 a, hS]

/-- **Unit-cost specialization**: with `w = 1`, decreasing `p i / w i` order is exactly
decreasing mass order (the T-2394 descending-mass theorem). -/
theorem unit_cost_good_iff (p : Fin m → ℚ) (l : List (Fin m)) :
    Good p (fun _ => 1) l ↔ l.Pairwise (fun a b => p b ≤ p a) := by
  unfold Good
  constructor
  · intro h
    exact List.Pairwise.imp (fun {a b} hab => by simpa using hab) h
  · intro h
    exact List.Pairwise.imp (fun {a b} hab => by simpa using hab) h

end HeavyAtom
