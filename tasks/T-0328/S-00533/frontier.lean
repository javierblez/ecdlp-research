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

structure Triple (α : Type) where
  first : α
  second : α
  third : α

def Triple.labels (B : Triple α) : List α := [B.first, B.second, B.third]

def Triple.indicator [DecidableEq α] (B : Triple α) : Query α :=
  fun x => decide (x ∈ B.labels)

structure Triple.Admissible [DecidableEq α] (allowed : Query α → Prop) (B : Triple α) : Prop where
  hasBlockQuery : allowed B.indicator
  separates : ∀ x ∈ B.labels, ∀ y ∈ B.labels, x ≠ y → ∃ q, allowed q ∧ q x ≠ q y

def population (blocks : List (Triple α)) : List α := blocks.flatMap Triple.labels

theorem population_length (blocks : List (Triple α)) : (population blocks).length = 3 * blocks.length := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    change (head.labels ++ population tail).length = 3 * (tail.length + 1)
    rw [List.length_append, ih]
    simp [Triple.labels]
    omega

theorem choose_ask {q : Query α} {yes no : Tree α} {xs : List α}
    (hy : yes.CorrectOn (xs.filter q)) (hn : no.CorrectOn (xs.filter fun x => !q x)) :
    (Tree.ask q yes no).CorrectOn xs := by
  intro x hx
  cases hq : q x with
  | false => simpa [Tree.run, hq] using hn x (by simp [hx, hq])
  | true => simpa [Tree.run, hq] using hy x (by simp [hx, hq])

theorem solve_two [DecidableEq α] {allowed : Query α → Prop} {B : Triple α}
    (adm : B.Admissible allowed) (xs : List α) (short : xs.length ≤ 2)
    (inside : ∀ x ∈ xs, x ∈ B.labels) :
    ∃ t : Tree α, t.Legal allowed ∧ t.depth ≤ 1 ∧ t.CorrectOn xs := by
  cases xs with
  | nil =>
    exact ⟨.leaf none, trivial, by simp [Tree.depth], by simp [Tree.CorrectOn]⟩
  | cons x xs =>
    cases xs with
    | nil =>
      exact ⟨.leaf (some x), trivial, by simp [Tree.depth], by simp [Tree.CorrectOn, Tree.run]⟩
    | cons y ys =>
      cases ys with
      | cons z zs => simp at short
      | nil =>
        by_cases eq : x = y
        · subst y
          exact ⟨.leaf (some x), trivial, by simp [Tree.depth], by simp [Tree.CorrectOn, Tree.run]⟩
        · obtain ⟨q, hq, distinct⟩ := adm.separates x (inside x (by simp)) y (inside y (by simp)) eq
          cases hx : q x <;> cases hy : q y
          · simp [hx, hy] at distinct
          · refine ⟨.ask q (.leaf (some y)) (.leaf (some x)), ?_, by simp [Tree.depth], ?_⟩
            · exact ⟨hq, trivial, trivial⟩
            · simp [Tree.CorrectOn, Tree.run, hx, hy]
          · refine ⟨.ask q (.leaf (some x)) (.leaf (some y)), ?_, by simp [Tree.depth], ?_⟩
            · exact ⟨hq, trivial, trivial⟩
            · simp [Tree.CorrectOn, Tree.run, hx, hy]
          · simp [hx, hy] at distinct

theorem solve_triple [DecidableEq α] {allowed : Query α → Prop} (B : Triple α)
    (adm : B.Admissible allowed) (nd : B.labels.Nodup) :
    ∃ t : Tree α, t.Legal allowed ∧ t.depth ≤ 2 ∧ t.CorrectOn B.labels := by
  have hxy : B.first ≠ B.second := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (by simp [eq])
  obtain ⟨q, hq, diff⟩ := adm.separates B.first (by simp [Triple.labels])
    B.second (by simp [Triple.labels]) hxy
  have onPositive : (B.labels.filter q).length ≤ 2 := by
    cases h1 : q B.first <;> cases h2 : q B.second <;> cases h3 : q B.third <;>
      simp [Triple.labels, h1, h2, h3] at diff ⊢
  have onNegative : (B.labels.filter fun x => !q x).length ≤ 2 := by
    cases h1 : q B.first <;> cases h2 : q B.second <;> cases h3 : q B.third <;>
      simp [Triple.labels, h1, h2, h3] at diff ⊢
  obtain ⟨yes, yl, yd, yc⟩ := solve_two adm _ onPositive (fun _ hx => (List.mem_filter.mp hx).1)
  obtain ⟨no, nl, nd, nc⟩ := solve_two adm _ onNegative (fun _ hx => (List.mem_filter.mp hx).1)
  refine ⟨.ask q yes no, ⟨hq, yl, nl⟩, ?_, choose_ask yc nc⟩
  have := Nat.max_le.mpr ⟨yd, nd⟩
  simp [Tree.depth]
  omega

theorem block_ask_correct [DecidableEq α] {B : Triple α} {yes no : Tree α} {ys ns : List α}
    (inside : ∀ x ∈ ys, x ∈ B.labels) (outside : ∀ x ∈ ns, x ∉ B.labels)
    (hy : yes.CorrectOn ys) (hn : no.CorrectOn ns) :
    (Tree.ask B.indicator yes no).CorrectOn (ys ++ ns) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simpa [Tree.run, Triple.indicator, inside x hx] using hy x hx
  · simpa [Tree.run, Triple.indicator, outside x hx] using hn x hx

def Attains [DecidableEq α] (allowed : Query α → Prop) (pop : List α) (h n : Nat) : Prop :=
  ∃ (t : Tree α) (xs : List α), t.Legal allowed ∧ t.depth ≤ h ∧ xs.Sublist pop ∧
    xs.length = n ∧ t.CorrectOn xs

theorem attains_empty [DecidableEq α] (allowed : Query α → Prop) (pop : List α) (h : Nat) :
    Attains allowed pop h 0 := by
  exact ⟨.leaf none, [], trivial, Nat.zero_le _, List.nil_sublist _, rfl, by simp [Tree.CorrectOn]⟩

theorem population_cons (B : Triple α) (bs : List (Triple α)) :
    population (B :: bs) = B.labels ++ population bs := rfl

theorem block_prefix [DecidableEq α] {B : Triple α} {bs : List (Triple α)}
    (nd : (population (B :: bs)).Nodup) :
    B.labels.Nodup ∧ (population bs).Nodup ∧ ∀ x ∈ population bs, x ∉ B.labels := by
  rw [population_cons] at nd
  have parts := List.nodup_append.mp nd
  exact ⟨parts.1, parts.2.1, fun x hx hx' => parts.2.2 x hx' x hx rfl⟩

theorem small_prefix [DecidableEq α] {allowed : Query α → Prop} (B : Triple α)
    (bs : List (Triple α)) (adm : B.Admissible allowed) (h : Nat) (sh : h ≤ 1) :
    Attains allowed (population (B :: bs)) h (min (population (B :: bs)).length (bound h)) := by
  cases h with
  | zero =>
    refine ⟨.leaf (some B.first), [B.first], trivial, by simp [Tree.depth], ?_, ?_, ?_⟩
    · rw [population_cons]
      exact (List.take_sublist (i := 1) B.labels).trans (List.sublist_append_left _ _)
    · simp [population_cons, Triple.labels, bound]
    · simp [Tree.CorrectOn, Tree.run]
  | succ h =>
    have eq : h = 0 := by omega
    subst h
    let xs := B.labels.take 2
    have subi : xs.Sublist B.labels := List.take_sublist (i := 2) _
    obtain ⟨t, tl, td, tc⟩ := solve_two adm xs (by simp [xs, Triple.labels])
      (fun _ hx => subi.subset hx)
    refine ⟨t, xs, tl, td, ?_, ?_, tc⟩
    · rw [population_cons]
      exact subi.trans (List.sublist_append_left _ _)
    · simp [xs, population_cons, Triple.labels, bound]

theorem depth_two [DecidableEq α] {allowed : Query α → Prop} (bs : List (Triple α))
    (adm : ∀ B ∈ bs, B.Admissible allowed) (nd : (population bs).Nodup) :
    Attains allowed (population bs) 2 (min (population bs).length (bound 2)) := by
  cases bs with
  | nil => exact attains_empty _ _ _
  | cons A bs =>
    obtain ⟨an, _, outside⟩ := block_prefix nd
    have aa := adm A (by simp)
    cases bs with
    | nil =>
      obtain ⟨t, tl, td, tc⟩ := solve_triple A aa an
      refine ⟨t, A.labels, tl, td, ?_, ?_, tc⟩
      · simp [population]
      · simp [population, Triple.labels, bound]
    | cons B bs =>
      have ba := adm B (by simp)
      let ys := A.labels.take 2
      let ns := B.labels.take 2
      have sy : ys.Sublist A.labels := List.take_sublist (i := 2) _
      have sn : ns.Sublist (population (B :: bs)) := by
        rw [population_cons]
        exact (List.take_sublist (i := 2) B.labels).trans (List.sublist_append_left _ _)
      obtain ⟨yes, yl, yd, yc⟩ := solve_two aa ys (by simp [ys, Triple.labels])
        (fun _ hx => sy.subset hx)
      obtain ⟨no, nl, nd, nc⟩ := solve_two ba ns (by simp [ns, Triple.labels])
        (fun _ hx => (List.take_sublist (i := 2) B.labels).subset hx)
      refine ⟨.ask A.indicator yes no, ys ++ ns, ⟨aa.hasBlockQuery, yl, nl⟩, ?_, ?_, ?_, ?_⟩
      · have hm := Nat.max_le.mpr ⟨yd, nd⟩
        simp [Tree.depth]
        omega
      · exact sy.append sn
      · simp [ys, ns, population_length, Triple.labels, bound]
        omega
      · exact block_ask_correct (fun _ hx => sy.subset hx) (fun x hx => outside x (sn.subset hx)) yc nc

theorem attains_large [DecidableEq α] {allowed : Query α → Prop} (extra : Nat)
    (bs : List (Triple α)) (adm : ∀ B ∈ bs, B.Admissible allowed) (nd : (population bs).Nodup) :
    Attains allowed (population bs) (extra + 2) (min (population bs).length (bound (extra + 2))) := by
  induction extra generalizing bs with
  | zero => exact depth_two bs adm nd
  | succ extra ih =>
    cases bs with
    | nil => exact attains_empty _ _ _
    | cons B bs =>
      obtain ⟨bn, tn, outside⟩ := block_prefix nd
      have ba := adm B (by simp)
      obtain ⟨yes, yl, yd, yc⟩ := solve_triple B ba bn
      obtain ⟨no, xs, nl, dd, sub, hlen, nc⟩ := ih bs (fun A hx => adm A (by simp [hx])) tn
      refine ⟨.ask B.indicator yes no, B.labels ++ xs, ⟨ba.hasBlockQuery, yl, nl⟩, ?_, ?_, ?_, ?_⟩
      · have hm : max yes.depth no.depth ≤ extra + 2 := Nat.max_le.mpr ⟨by omega, dd⟩
        simp [Tree.depth]
        omega
      · exact sub.append_left B.labels
      · have hp : (population (B :: bs)).length = 3 + (population bs).length := by
          simp [population_cons, Triple.labels]
          omega
        rw [List.length_append, hlen, hp, bound_two_add, bound_two_add]
        simp only [Triple.labels, List.length_cons, List.length_nil]
        omega
      · exact block_ask_correct (fun _ hx => hx) (fun x hx => outside x (sub.subset hx)) yc nc

theorem attains_every_depth [DecidableEq α] {allowed : Query α → Prop} (bs : List (Triple α))
    (adm : ∀ B ∈ bs, B.Admissible allowed) (nd : (population bs).Nodup) (h : Nat) :
    Attains allowed (population bs) h (min (population bs).length (bound h)) := by
  cases h with
  | zero =>
    cases bs with
    | nil => exact attains_empty _ _ _
    | cons B bs => exact small_prefix B bs (adm B (by simp)) 0 (by decide)
  | succ h =>
    cases h with
    | zero =>
      cases bs with
      | nil => exact attains_empty _ _ _
      | cons B bs => exact small_prefix B bs (adm B (by simp)) 1 (by decide)
    | succ h => exact attains_large h bs adm nd

theorem exact_capacity [DecidableEq α] {allowed : Query α → Prop} (bs : List (Triple α))
    (adm : ∀ B ∈ bs, B.Admissible allowed) (nd : (population bs).Nodup)
    (capped : QueryBound (population bs) allowed) (h : Nat) :
    (∀ t : Tree α, t.Legal allowed → t.depth ≤ h →
      hits t (population bs) ≤ min (population bs).length (bound h)) ∧
    (∃ t : Tree α, t.Legal allowed ∧ t.depth ≤ h ∧
      hits t (population bs) = min (population bs).length (bound h)) := by
  have upper : ∀ t : Tree α, t.Legal allowed → t.depth ≤ h →
      hits t (population bs) ≤ min (population bs).length (bound h) := by
    intro t ht hd
    have hm := universal_upper nd capped h t (population bs) (List.Sublist.refl _) ht hd
    have hn := hits_le_length t (population bs)
    omega
  obtain ⟨t, xs, tl, td, sub, hlen, tc⟩ := attains_every_depth bs adm nd h
  have low := hits_mono t sub
  rw [hits_of_correct _ _ tc, hlen] at low
  exact ⟨upper, t, tl, td, Nat.le_antisymm (upper t tl td) low⟩

theorem saturation_threshold (bs : List (Triple α)) (h : Nat) :
    min (population bs).length (bound h) = (population bs).length ↔
      bs.length = 0 ∨ bs.length + 1 ≤ h := by
  rw [population_length]
  match h with
  | 0 =>
    change min (3 * bs.length) 1 = 3 * bs.length ↔ bs.length = 0 ∨ bs.length + 1 ≤ 0
    omega
  | 1 =>
    change min (3 * bs.length) 2 = 3 * bs.length ↔ bs.length = 0 ∨ bs.length + 1 ≤ 1
    omega
  | h + 2 =>
    rw [bound_two_add]
    omega

theorem uniform_seed_bound [DecidableEq α] {allowed : Query α → Prop} {pop : List α}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (h : Nat) (seeds : List (Tree α))
    (valid : ∀ t ∈ seeds, t.Legal allowed ∧ t.depth ≤ h) :
    (seeds.map (fun t => hits t pop)).sum ≤ seeds.length * min pop.length (bound h) := by
  induction seeds with
  | nil => simp
  | cons t ts ih =>
    have vh := valid t (by simp)
    have tail := ih (fun t ht => valid t (by simp [ht]))
    have thisBound := universal_upper nd capped h t pop (List.Sublist.refl _) vh.1 vh.2
    have thisLength := hits_le_length t pop
    have head : hits t pop ≤ min pop.length (bound h) := by omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end TripleCapacity

namespace TripleCapacity

def pathLength : Tree α → α → Nat
  | .leaf _, _ => 0
  | .ask q yes no, x => 1 + if q x then pathLength yes x else pathLength no x

def totalPath (t : Tree α) : List α → Nat
  | [] => 0
  | x :: xs => pathLength t x + totalPath t xs

theorem totalPath_ask (q : Query α) (yes no : Tree α) (xs : List α) :
    totalPath (.ask q yes no) xs =
      xs.length + totalPath yes (xs.filter q) + totalPath no (xs.filter fun x => !q x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hq : q x <;>
      simp [totalPath, pathLength, hq, ih, Nat.add_assoc, Nat.add_left_comm]

theorem filter_lengths (q : Query α) (xs : List α) :
    (xs.filter q).length + (xs.filter fun x => !q x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hq : q x <;> simp [hq] <;> omega

def cost : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 5
  | 4 => 8
  | h + 5 => h + 10 + cost (h + 2)

theorem cost_increment_three : ∀ n : Nat, cost (n + 2) + 3 ≤ cost (n + 3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have ih := cost_increment_three n
    change (n + 10 + cost (n + 2)) + 3 ≤ (n + 1 + 10 + cost (n + 3))
    omega

theorem cost_split (p n : Nat) (cap : p ≤ 3) :
    cost (p + n) ≤ p + n + cost p + cost n := by
  match p with
  | 0 => simp [cost]
  | 1 =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | n + 4 =>
      have i1 := cost_increment_three n
      have i2 := cost_increment_three (n + 1)
      change cost (n + 3) + 3 ≤ cost (n + 4) at i2
      rw [show 1 + (n + 4) = n + 5 by omega, cost]
      change n + 10 + cost (n + 2) ≤ n + 5 + 0 + cost (n + 4)
      omega
  | 2 =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      have i1 := cost_increment_three n
      rw [show 2 + (n + 3) = n + 5 by omega, cost]
      change n + 10 + cost (n + 2) ≤ n + 5 + 2 + cost (n + 3)
      omega
  | 3 =>
    match n with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      rw [show 3 + (n + 2) = n + 5 by omega, cost]
      change n + 10 + cost (n + 2) ≤ n + 5 + 5 + cost (n + 2)
      omega
  | p + 4 => omega

theorem zero_error_cost_lower [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (t : Tree α) (xs : List α)
    (sub : xs.Sublist pop) (legal : t.Legal allowed) (correct : t.CorrectOn xs) :
    cost xs.length ≤ totalPath t xs := by
  induction t generalizing xs with
  | leaf guess =>
    have h := hits_leaf guess xs (sub.nodup nd)
    rw [hits_of_correct _ _ correct] at h
    match he : xs.length with
    | 0 => simp [cost]
    | 1 => simp [cost]
    | h + 2 => omega
  | ask q yes no iy ino =>
    have hleg : allowed q ∧ yes.Legal allowed ∧ no.Legal allowed := legal
    have hy : (xs.filter q).Sublist pop := List.filter_sublist.trans sub
    have hn : (xs.filter fun x => !q x).Sublist pop := List.filter_sublist.trans sub
    have yc : yes.CorrectOn (xs.filter q) := by
      intro x hx
      obtain ⟨mem, hq⟩ := List.mem_filter.mp hx
      simpa [Tree.run, hq] using correct x mem
    have nc : no.CorrectOn (xs.filter fun x => !q x) := by
      intro x hx
      obtain ⟨mem, hq⟩ := List.mem_filter.mp hx
      have hq' : q x = false := by cases hq' : q x <;> simp_all
      simpa [Tree.run, hq'] using correct x mem
    have yl := iy (xs.filter q) hy hleg.2.1 yc
    have nl := ino (xs.filter fun x => !q x) hn hleg.2.2 nc
    have hp := Nat.le_trans (sub.filter q).length_le (capped q hleg.1)
    have hb := cost_split _ (xs.filter (fun x => !q x)).length hp
    rw [filter_lengths] at hb
    rw [totalPath_ask]
    omega

theorem cost_triple_population (m : Nat) :
    2 * cost (3 * (m + 1)) + 6 = 3 * (m + 1) * (m + 1) + 13 * (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have recur : cost (3 * (m + 1 + 1)) = 3 * (m + 1 + 1) + 5 + cost (3 * (m + 1)) := by
      rw [show 3 * (m + 1 + 1) = (3 * m + 1) + 5 by omega, cost]
      congr 1 <;> omega
    rw [recur]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at ih ⊢
    omega

theorem pathLength_le_depth (t : Tree α) (x : α) : pathLength t x ≤ t.depth := by
  induction t with
  | leaf => simp [pathLength, Tree.depth]
  | ask q yes no iy ino =>
    have yl := Nat.le_trans iy (Nat.le_max_left yes.depth no.depth)
    have nl := Nat.le_trans ino (Nat.le_max_right yes.depth no.depth)
    cases hq : q x <;> simp [pathLength, Tree.depth, hq] <;> omega

theorem totalPath_le_depth (t : Tree α) (xs : List α) : totalPath t xs ≤ xs.length * t.depth := by
  induction xs with
  | nil => simp [totalPath]
  | cons x xs ih =>
    have hx := pathLength_le_depth t x
    simp only [totalPath, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem solve_two_cost [DecidableEq α] {allowed : Query α → Prop} {B : Triple α}
    (adm : B.Admissible allowed) (xs : List α) (short : xs.length ≤ 2)
    (inside : ∀ x ∈ xs, x ∈ B.labels) :
    ∃ t : Tree α, t.Legal allowed ∧ t.CorrectOn xs ∧ totalPath t xs ≤ 2 * (xs.length - 1) := by
  cases xs with
  | nil => exact ⟨.leaf none, trivial, by simp [Tree.CorrectOn], by simp [totalPath]⟩
  | cons x xs =>
    cases xs with
    | nil =>
      exact ⟨.leaf (some x), trivial, by simp [Tree.CorrectOn, Tree.run], by simp [totalPath, pathLength]⟩
    | cons y ys =>
      cases ys with
      | cons z zs => simp at short
      | nil =>
        obtain ⟨t, tl, td, tc⟩ := solve_two adm [x, y] short inside
        have total := totalPath_le_depth t [x, y]
        simp only [List.length_cons, List.length_nil] at total ⊢
        exact ⟨t, tl, tc, by omega⟩

theorem solve_triple_cost [DecidableEq α] {allowed : Query α → Prop} (B : Triple α)
    (adm : B.Admissible allowed) (nd : B.labels.Nodup) :
    ∃ t : Tree α, t.Legal allowed ∧ t.CorrectOn B.labels ∧ totalPath t B.labels ≤ 5 := by
  have hxy : B.first ≠ B.second := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (by simp [eq])
  obtain ⟨q, hq, diff⟩ := adm.separates B.first (by simp [Triple.labels])
    B.second (by simp [Triple.labels]) hxy
  have onPositive : (B.labels.filter q).length ≤ 2 := by
    cases h1 : q B.first <;> cases h2 : q B.second <;> cases h3 : q B.third <;>
      simp [Triple.labels, h1, h2, h3] at diff ⊢
  have onNegative : (B.labels.filter fun x => !q x).length ≤ 2 := by
    cases h1 : q B.first <;> cases h2 : q B.second <;> cases h3 : q B.third <;>
      simp [Triple.labels, h1, h2, h3] at diff ⊢
  obtain ⟨yes, yl, yc, yd⟩ := solve_two_cost adm _ onPositive (fun _ hx => (List.mem_filter.mp hx).1)
  obtain ⟨no, nl, nc, nd⟩ := solve_two_cost adm _ onNegative (fun _ hx => (List.mem_filter.mp hx).1)
  refine ⟨.ask q yes no, ⟨hq, yl, nl⟩, choose_ask yc nc, ?_⟩
  have hs : B.labels.length = 3 := rfl
  have total := filter_lengths q B.labels
  rw [totalPath_ask]
  omega

theorem exact_triple_cost [DecidableEq α] {allowed : Query α → Prop} (bs : List (Triple α))
    (adm : ∀ B ∈ bs, B.Admissible allowed) (nd : (population bs).Nodup)
    (capped : QueryBound (population bs) allowed) :
    ∃ t : Tree α, t.Legal allowed ∧ t.CorrectOn (population bs) ∧
      totalPath t (population bs) = cost (population bs).length := by
  have upper_attain : ∃ t : Tree α, t.Legal allowed ∧ t.CorrectOn (population bs) ∧
      totalPath t (population bs) ≤ cost (population bs).length := by
    clear capped
    induction bs with
    | nil => exact ⟨.leaf none, trivial, by simp [population, Tree.CorrectOn], by simp [population, totalPath, cost]⟩
    | cons B bs ih =>
      obtain ⟨bn, tn, outside⟩ := block_prefix nd
      have ba := adm B (by simp)
      obtain ⟨yes, yl, yc, ycost⟩ := solve_triple_cost B ba bn
      cases bs with
      | nil =>
        exact ⟨yes, yl, by simpa [population] using yc,
          by simpa [population, Triple.labels, cost] using ycost⟩
      | cons A bs =>
        obtain ⟨no, nl, nc, ncost⟩ := ih (fun C hc => adm C (by simp [hc])) tn
        refine ⟨.ask B.indicator yes no, ⟨ba.hasBlockQuery, yl, nl⟩, ?_, ?_⟩
        · exact block_ask_correct (fun _ hx => hx) outside yc nc
        · rw [totalPath_ask]
          have hpos : ((population (B :: A :: bs)).filter B.indicator) = B.labels := by
            rw [population_cons, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
            · simp
            · intro x hx
              simpa [Triple.indicator] using outside x hx
            · intro x hx
              simpa [Triple.indicator] using hx
          have hneg : ((population (B :: A :: bs)).filter fun x => !B.indicator x) = population (A :: bs) := by
            rw [population_cons, List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr]
            · simp
            · intro x hx
              simpa [Triple.indicator] using outside x hx
            · intro x hx
              simpa [Triple.indicator] using hx
          rw [hpos, hneg]
          have hp : (population (B :: A :: bs)).length = (3 * bs.length + 1) + 5 := by
            rw [population_length]
            simp only [List.length_cons]
            omega
          have ht : (population (A :: bs)).length = (3 * bs.length + 1) + 2 := by
            rw [population_length]
            simp only [List.length_cons]
            omega
          rw [hp, cost, ← ht]
          omega
  obtain ⟨t, tl, tc, ht⟩ := upper_attain
  have lower := zero_error_cost_lower nd capped t _ (List.Sublist.refl _) tl tc
  exact ⟨t, tl, tc, Nat.le_antisymm ht lower⟩

end TripleCapacity

namespace TripleCapacity

def increment : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 3
  | 4 => 4
  | n+5 => 1 + increment (n+2)

theorem cost_increment : ∀ n : Nat, cost (n+1) = cost n + increment n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n+5 => by
    have ih := cost_increment (n+2)
    change cost (n+3) = cost (n+2) + increment (n+2) at ih
    change (n+1+10) + cost (n+3) = (n+10) + cost (n+2) + (1+increment (n+2))
    omega

theorem increment_step : ∀ n : Nat, increment n ≤ increment (n+1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n+5 => by
    have ih := increment_step (n+2)
    change increment (n+2) ≤ increment (n+3) at ih
    change 1 + increment (n+2) ≤ 1 + increment (n+3)
    omega

theorem increment_le (m n : Nat) (le : m ≤ n) : increment m ≤ increment n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases exactSize : m = n+1
    · subst m
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (increment_step n)

theorem cost_le_increment (n : Nat) : cost (n+1) ≤ n * increment (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [cost_increment (n+1)]
    have part : cost (n+1) + increment (n+1) ≤ (n+1) * increment (n+1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.le_trans part (Nat.mul_le_mul_left (n+1) (increment_step (n+1)))

theorem cost_slope_le (m n : Nat) (le : m ≤ n) :
    (n-1) * cost m ≤ cost n * (m-1) := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    decide
  | succ n ih =>
    by_cases eq : m = n+1
    · subst m
      rw [Nat.mul_comm]
      exact Nat.le_refl _
    · have lt : m ≤ n := by omega
      cases n with
      | zero =>
        have : m = 0 := by omega
        subst m
        decide
      | succ n =>
        cases m with
        | zero => simp [cost]
        | succ m =>
          have tail := ih lt
          have step := Nat.mul_le_mul_left m (increment_le (m+1) (n+1) lt)
          have head := Nat.le_trans (cost_le_increment m) step
          rw [cost_increment (n+1)]
          simp only [Nat.succ_sub_one, Nat.add_mul, Nat.one_mul] at tail ⊢
          rw [Nat.mul_comm (increment (n+1)) m]
          omega

theorem error_penalty [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (N : Nat) (t : Tree α) (xs : List α)
    (sub : xs.Sublist pop) (size : xs.length ≤ N) (legal : t.Legal allowed) :
    (N-1)*totalPath t xs + cost N*(xs.length-hits t xs) ≥ (N-1)*cost xs.length := by
  induction t generalizing xs with
  | leaf guess =>
    have hit := hits_leaf guess xs (sub.nodup nd)
    have slope := cost_slope_le xs.length N size
    have hn : xs.length - 1 ≤ xs.length - hits (.leaf guess) xs := by omega
    have mass := Nat.mul_le_mul_left (cost N) hn
    omega
  | ask q yes no iy ino =>
    have hleg : allowed q ∧ yes.Legal allowed ∧ no.Legal allowed := legal
    let ys := xs.filter q
    let ns := xs.filter fun x => !q x
    have ysS : ys.Sublist xs := List.filter_sublist
    have nsS : ns.Sublist xs := List.filter_sublist
    have yl := iy ys (ysS.trans sub) (Nat.le_trans ysS.length_le size) hleg.2.1
    have nl := ino ns (nsS.trans sub) (Nat.le_trans nsS.length_le size) hleg.2.2
    have hlen : ys.length + ns.length = xs.length := filter_lengths q xs
    have hy := hits_le_length yes ys
    have hn := hits_le_length no ns
    have cap : ys.length ≤ 3 := Nat.le_trans (sub.filter q).length_le (capped q hleg.1)
    have triangle := cost_split ys.length ns.length cap
    rw [hlen] at triangle
    have scale := Nat.mul_le_mul_left (N-1) triangle
    have deficit : xs.length - (hits yes ys + hits no ns) = (ys.length - hits yes ys) + (ns.length - hits no ns) := by omega
    rw [totalPath_ask, hits_ask]
    change (N-1)*(xs.length+totalPath yes ys+totalPath no ns) +
      cost N*(xs.length-(hits yes ys+hits no ns)) ≥ (N-1)*cost xs.length
    rw [deficit]
    simp only [Nat.mul_add] at scale ⊢
    omega

theorem exact_error_lower [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (positive : 0 < pop.length)
    (t : Tree α) (legal : t.Legal allowed) :
    (pop.length-1)*totalPath t pop + cost pop.length ≥ cost pop.length * hits t pop := by
  let N := pop.length
  let K := hits t pop
  have penalty := error_penalty nd capped N t pop (List.Sublist.refl _) (by simp [N]) legal
  have capacity : K ≤ N := hits_le_length t pop
  have ne : N-1+1 = N := by omega
  have addHits : N-K+K=N := by omega
  have one : (N-1)*cost N+cost N=cost N*N := by
    calc
      (N-1)*cost N+cost N = (N-1+1)*cost N := by rw [Nat.add_mul, Nat.one_mul]
      _ = cost N*N := by rw [ne, Nat.mul_comm]
  have two : cost N*(N-K)+cost N*K=cost N*N := by rw [← Nat.mul_add, addHits]
  change (N-1)*totalPath t pop + cost N ≥ cost N*K
  change (N-1)*totalPath t pop + cost N*(N-K) ≥ (N-1)*cost N at penalty
  omega

def summedHitCount [DecidableEq α] (ts : List (Tree α)) (pop : List α) : Nat :=
  (ts.map fun t => hits t pop).sum

def summedPathLength (ts : List (Tree α)) (pop : List α) : Nat :=
  (ts.map fun t => totalPath t pop).sum

theorem exact_seed_lower [DecidableEq α] {pop : List α} {allowed : Query α → Prop}
    (nd : pop.Nodup) (capped : QueryBound pop allowed) (positive : 0 < pop.length)
    (ts : List (Tree α)) (valid : ∀ t ∈ ts, t.Legal allowed) :
    (pop.length-1)*summedPathLength ts pop + (cost pop.length)*ts.length ≥
      (cost pop.length)*summedHitCount ts pop := by
  induction ts with
  | nil => simp [summedHitCount, summedPathLength]
  | cons t ts ih =>
    have tail := ih (fun u hu => valid u (by simp [hu]))
    have head := exact_error_lower nd capped positive t (valid t (by simp))
    simp only [summedHitCount, summedPathLength, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_add, Nat.mul_one] at tail ⊢
    omega

theorem exact_seed_achieved [DecidableEq α] {allowed : Query α → Prop} (bs : List (Triple α))
    (adm : ∀ B ∈ bs, B.Admissible allowed) (nd : (population bs).Nodup)
    (capped : QueryBound (population bs) allowed) (nonempty : bs ≠ []) (fullCount guessCount : Nat) :
    ∃ ts : List (Tree α),
      (∀ t ∈ ts, t.Legal allowed) ∧
      ts.length = fullCount+guessCount ∧
      summedHitCount ts (population bs) = fullCount*(population bs).length+guessCount ∧
      summedPathLength ts (population bs) = fullCount*cost (population bs).length := by
  obtain ⟨full, fl, fc, fp⟩ := exact_triple_cost bs adm nd capped
  cases bs with
  | nil => exact False.elim (nonempty rfl)
  | cons B bs =>
    let pop := population (B :: bs)
    let guess : Tree α := .leaf (some B.first)
    have hsub : [B.first].Sublist pop := by
      change [B.first].Sublist (B.labels ++ population bs)
      exact (List.take_sublist (i := 1) B.labels).trans (List.sublist_append_left _ _)
    have good : guess.CorrectOn [B.first] := by simp [guess, Tree.CorrectOn, Tree.run]
    have gh : hits guess pop = 1 := by
      have lower := hits_mono guess hsub
      rw [hits_of_correct _ _ good] at lower
      have upper := hits_leaf (some B.first) pop nd
      change hits guess pop ≤ 1 at upper
      have low : 1 ≤ hits guess pop := by simpa using lower
      exact Nat.le_antisymm upper low
    have gp : totalPath guess pop = 0 := by
      induction pop using List.rec with
      | nil => rfl
      | cons x xs ih => simp [totalPath, pathLength, guess, ih]
    have fh : hits full pop = pop.length := hits_of_correct _ _ fc
    refine ⟨List.replicate fullCount full ++ List.replicate guessCount guess, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.eq_of_mem_replicate ht with rfl
        exact fl
      · rcases List.eq_of_mem_replicate ht with rfl
        trivial
    · simp
    · change summedHitCount (List.replicate fullCount full ++ List.replicate guessCount guess) pop = fullCount*pop.length+guessCount
      simp [summedHitCount, fh, gh]
    · change summedPathLength (List.replicate fullCount full ++ List.replicate guessCount guess) pop = fullCount * cost pop.length
      have fp' : totalPath full pop = cost pop.length := fp
      simp [summedPathLength, fp', gp]

end TripleCapacity
