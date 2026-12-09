namespace TripleCapacity

abbrev Query (α : Type) := α → Bool

inductive Tree (α : Type) where
  | leaf (guess : Option α)
  | ask (query : Query α) (yes no : Tree α)

def Tree.run : Tree α → α → Option α
  | .leaf guess, _ => guess
  | .ask q yes no, x => if q x then yes.run x else no.run x

def Tree.depth : Tree α → Nat
  | .leaf _ => 0
  | .ask _ yes no => max yes.depth no.depth + 1

def Tree.Legal (allowed : Query α → Prop) : Tree α → Prop
  | .leaf _ => True
  | .ask q yes no => allowed q ∧ yes.Legal allowed ∧ no.Legal allowed

def Tree.CorrectOn (t : Tree α) (xs : List α) : Prop :=
  ∀ x ∈ xs, t.run x = some x

def hits [DecidableEq α] (t : Tree α) : List α → Nat
  | [] => 0
  | x :: xs => (if t.run x = some x then 1 else 0) + hits t xs

theorem hits_eq_filter [DecidableEq α] (t : Tree α) (xs : List α) :
    hits t xs = (xs.filter fun x => decide (t.run x = some x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : t.run x = some x <;> simp [hits, ih, h, Nat.add_comm]

theorem hits_le_length [DecidableEq α] (t : Tree α) (xs : List α) :
    hits t xs ≤ xs.length := by
  rw [hits_eq_filter]
  exact List.Sublist.length_le List.filter_sublist

theorem hits_mono [DecidableEq α] (t : Tree α) {xs ys : List α} (h : xs.Sublist ys) :
    hits t xs ≤ hits t ys := by
  simp only [hits_eq_filter]
  exact (h.filter _).length_le

theorem hits_of_correct [DecidableEq α] (t : Tree α) (xs : List α) (hc : t.CorrectOn xs) :
    hits t xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hc x (by simp)
    have ht : t.CorrectOn xs := fun x hx => hc x (by simp [hx])
    simp [hits, hx, ih ht, Nat.add_comm]

theorem hits_zero_of [DecidableEq α] (t : Tree α) (xs : List α)
    (hc : ∀ x ∈ xs, t.run x ≠ some x) : hits t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hc x (by simp)
    have ht : ∀ x ∈ xs, t.run x ≠ some x := fun x hx => hc x (by simp [hx])
    simp [hits, hx, ih ht]

theorem hits_leaf [DecidableEq α] (guess : Option α) (xs : List α) (nd : xs.Nodup) :
    hits (.leaf guess) xs ≤ 1 := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    by_cases h : guess = some x
    · have hz : hits (.leaf guess) xs = 0 := by
        apply hits_zero_of
        intro y hy he
        have hxy : x = y := Option.some.inj (h.symm.trans he)
        exact hn.1 (hxy ▸ hy)
      subst guess
      simp [hits, Tree.run, hz]
    · simpa [hits, Tree.run, h] using ih hn.2

theorem hits_ask [DecidableEq α] (q : Query α) (yes no : Tree α) (xs : List α) :
    hits (.ask q yes no) xs = hits yes (xs.filter q) + hits no (xs.filter fun x => !q x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hq : q x <;>
      simp [hits, Tree.run, hq, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def bound : Nat → Nat
  | 0 => 1
  | h + 1 => bound h + min 3 (bound h)

theorem bound_pos (h : Nat) : 1 ≤ bound h := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 1 ≤ bound h + min 3 (bound h)
    omega

theorem bound_two_add (h : Nat) : bound (h + 2) = 3 * h + 4 := by
  induction h with
  | zero => decide
  | succ h ih =>
    change bound (h + 2) + min 3 (bound (h + 2)) = 3 * (h + 1) + 4
    rw [ih, Nat.min_eq_left (by omega)]
    omega

theorem bound_formula (h : Nat) :
    bound h = if h = 0 then 1 else if h = 1 then 2 else 3 * h - 2 := by
  match h with
  | 0 => rfl
  | 1 => rfl
  | h + 2 =>
    rw [bound_two_add]
    have nz : h + 2 ≠ 0 := by omega
    have no : h + 2 ≠ 1 := by omega
    simp only [nz, no, ite_false]
    omega

def QueryBound (pop : List α) (allowed : Query α → Prop) : Prop :=
  ∀ q, allowed q → (pop.filter q).length ≤ 3

theorem universal_upper [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (h : Nat)
    (t : Tree α) (xs : List α) (hxs : xs.Sublist pop)
    (legal : t.Legal allowed) (depth : t.depth ≤ h) : hits t xs ≤ bound h := by
  induction h generalizing t xs with
  | zero =>
    cases t with
    | leaf guess => exact hits_leaf guess xs (hxs.nodup nd)
    | ask q yes no => simp [Tree.depth] at depth
  | succ h ih =>
    cases t with
    | leaf guess => exact Nat.le_trans (hits_leaf guess xs (hxs.nodup nd)) (bound_pos _)
    | ask q yes no =>
      have hleg : allowed q ∧ yes.Legal allowed ∧ no.Legal allowed := legal
      have hd : max yes.depth no.depth ≤ h := by simpa [Tree.depth] using depth
      have ds := Nat.max_le.mp hd
      have hy : (xs.filter q).Sublist pop := List.filter_sublist.trans hxs
      have hn : (xs.filter fun x => !q x).Sublist pop := List.filter_sublist.trans hxs
      have yy := ih yes _ hy hleg.2.1 ds.1
      have nn := ih no _ hn hleg.2.2 ds.2
      have hh := Nat.le_trans (hits_le_length yes (xs.filter q))
        (Nat.le_trans (hxs.filter q).length_le (capped q hleg.1))
      rw [hits_ask]
      change hits yes (xs.filter q) + hits no (xs.filter fun x => !q x) ≤ bound h + min 3 (bound h)
      omega


def pathLength : Tree α → α → Nat
  | .leaf _, _ => 0
  | .ask q yes no, x => 1 + if q x then pathLength yes x else pathLength no x

def totalPath (t : Tree α) : List α → Nat
  | [] => 0
  | x :: xs => pathLength t x + totalPath t xs

def truncate : Nat → Tree α → Tree α
  | _, .leaf guess => .leaf guess
  | 0, .ask _ _ _ => .leaf none
  | h + 1, .ask q yes no => .ask q (truncate h yes) (truncate h no)

theorem truncate_run (t : Tree α) (h : Nat) (x : α) :
    (truncate h t).run x = if pathLength t x ≤ h then t.run x else none := by
  induction t generalizing h with
  | leaf => simp [truncate, Tree.run, pathLength]
  | ask q yes no iy ino =>
    cases h with
    | zero => cases hq : q x <;> simp [truncate, Tree.run, pathLength, hq]
    | succ h =>
      have y : 1 + pathLength yes x ≤ h + 1 ↔ pathLength yes x ≤ h := by omega
      have n : 1 + pathLength no x ≤ h + 1 ↔ pathLength no x ≤ h := by omega
      cases hq : q x <;>
        simp [truncate, Tree.run, pathLength, hq, iy, ino, y, n]

theorem truncate_depth (t : Tree α) (h : Nat) : (truncate h t).depth ≤ h := by
  induction t generalizing h with
  | leaf => simp [truncate, Tree.depth]
  | ask q yes no iy ino =>
    cases h with
    | zero => simp [truncate, Tree.depth]
    | succ h =>
      have hm := Nat.max_le.mpr ⟨iy h, ino h⟩
      simp [truncate, Tree.depth]
      omega

theorem truncate_legal {allowed : Query α → Prop} (t : Tree α) (h : Nat) (legal : t.Legal allowed) :
    (truncate h t).Legal allowed := by
  induction t generalizing h with
  | leaf => simp [truncate, Tree.Legal]
  | ask q yes no iy ino =>
    cases h with
    | zero => trivial
    | succ h => exact ⟨legal.1, iy h legal.2.1, ino h legal.2.2⟩

def late (t : Tree α) (xs : List α) (h : Nat) : Nat :=
  (xs.filter fun x => decide (h < pathLength t x)).length

theorem hits_le_truncate_add_late [DecidableEq α] (t : Tree α) (xs : List α) (h : Nat) :
    hits t xs ≤ hits (truncate h t) xs + late t xs h := by
  induction xs with
  | nil => simp [hits, late]
  | cons x xs ih =>
    by_cases close : pathLength t x ≤ h
    · have notLate : ¬h < pathLength t x := by omega
      simp [hits, late, truncate_run, close, notLate] at *
      omega
    · have isLate : h < pathLength t x := by omega
      simp [hits, late, truncate_run, close, isLate] at *
      split <;> omega

theorem late_lower [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (t : Tree α) (legal : t.Legal allowed) (h : Nat) :
    hits t pop - min pop.length (bound h) ≤ late t pop h := by
  have upper := universal_upper nd capped h (truncate h t) pop (List.Sublist.refl _)
    (truncate_legal t h legal) (truncate_depth t h)
  have popSize := hits_le_length (truncate h t) pop
  have hitsSplit := hits_le_truncate_add_late t pop h
  omega

def lateSum (t : Tree α) (xs : List α) : Nat → Nat
  | 0 => 0
  | h + 1 => lateSum t xs h + late t xs h

theorem lateSum_nil (t : Tree α) (h : Nat) : lateSum t [] h = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [lateSum, late, ih]

theorem lateSum_cons (t : Tree α) (x : α) (xs : List α) (h : Nat) :
    lateSum t (x :: xs) h = lateSum t xs h + min h (pathLength t x) := by
  induction h with
  | zero => simp [lateSum]
  | succ h ih =>
    have eq : late t (x :: xs) h = late t xs h + if h < pathLength t x then 1 else 0 := by
      by_cases hl : h < pathLength t x <;> simp [late, hl]
    simp only [lateSum, ih, eq]
    split <;> omega

theorem lateSum_le_total (t : Tree α) (xs : List α) (h : Nat) : lateSum t xs h ≤ totalPath t xs := by
  induction xs with
  | nil => simp [lateSum_nil, totalPath]
  | cons x xs ih => rw [lateSum_cons, totalPath]; omega

def successShortfall [DecidableEq α] (t : Tree α) (xs : List α) : Nat → Nat
  | 0 => 0
  | h + 1 => successShortfall t xs h + (hits t xs - min xs.length (bound h))

theorem finite_horizon_barrier [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (t : Tree α) (legal : t.Legal allowed) (H : Nat) :
    successShortfall t pop H ≤ totalPath t pop := by
  apply Nat.le_trans _ (lateSum_le_total t pop H)
  induction H with
  | zero => simp [successShortfall, lateSum]
  | succ h ih =>
    have lower := late_lower nd capped t legal h
    simp only [successShortfall, lateSum]
    omega

def seedHits [DecidableEq α] (ts : List (Tree α)) (pop : List α) : Nat :=
  (ts.map fun t => hits t pop).sum

def seedLate (ts : List (Tree α)) (pop : List α) (h : Nat) : Nat :=
  (ts.map fun t => late t pop h).sum

def seedPaths (ts : List (Tree α)) (pop : List α) : Nat :=
  (ts.map fun t => totalPath t pop).sum

theorem seed_head_plus_late [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (ts : List (Tree α))
    (legal : ∀ t ∈ ts, t.Legal allowed) (h : Nat) :
    seedHits ts pop ≤ ts.length * min pop.length (bound h) + seedLate ts pop h := by
  induction ts with
  | nil => simp [seedHits, seedLate]
  | cons t ts ih =>
    have tail := ih (fun u hu => legal u (by simp [hu]))
    have l := late_lower nd capped t (legal t (by simp)) h
    simp only [seedHits, seedLate, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul] at tail ⊢
    omega

def seedShortfall [DecidableEq α] (ts : List (Tree α)) (pop : List α) : Nat → Nat
  | 0 => 0
  | h + 1 => seedShortfall ts pop h + (seedHits ts pop - ts.length * min pop.length (bound h))

def seedLateSum (ts : List (Tree α)) (pop : List α) (h : Nat) : Nat :=
  (ts.map fun t => lateSum t pop h).sum

theorem seedLateSum_zero (ts : List (Tree α)) (pop : List α) : seedLateSum ts pop 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [seedLateSum, lateSum] using ih

theorem seedLateSum_next (ts : List (Tree α)) (pop : List α) (h : Nat) :
    seedLateSum ts pop (h + 1) = seedLateSum ts pop h + seedLate ts pop h := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [seedLateSum, seedLate, List.map_cons, List.sum_cons, lateSum] at ih ⊢
    omega

theorem seedLateSum_le_paths (ts : List (Tree α)) (pop : List α) (h : Nat) :
    seedLateSum ts pop h ≤ seedPaths ts pop := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have head := lateSum_le_total t pop h
    simp only [seedLateSum, seedPaths, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem finite_seed_barrier [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (ts : List (Tree α))
    (legal : ∀ t ∈ ts, t.Legal allowed) (H : Nat) :
    seedShortfall ts pop H ≤ seedPaths ts pop := by
  apply Nat.le_trans _ (seedLateSum_le_paths ts pop H)
  induction H with
  | zero => simp [seedShortfall, seedLateSum_zero]
  | succ h ih =>
    have head := seed_head_plus_late nd capped ts legal h
    rw [seedShortfall, seedLateSum_next]
    omega

end TripleCapacity
