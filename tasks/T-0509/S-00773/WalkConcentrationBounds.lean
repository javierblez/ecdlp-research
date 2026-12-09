namespace WalkConcentrationBounds

/-- Prime predicate on natural numbers. -/
def IsPrime (r : Nat) : Prop :=
  2 ≤ r ∧ ∀ d : Nat, d ∣ r → d = 1 ∨ d = r

/-- All elements of `Fin n` as a list `[0, 1, ..., n - 1]`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

/-- Sum of a `Nat`-valued function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; omega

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
  | cons x xs ih => simp [listSum, ih]; omega

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem listSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Nat.mul_add]

theorem listSum_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Nat.add_mul]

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

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [finList, ih]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold finList
    rcases Fin.lastCases (motive := fun x => x ∈ (finList n).map Fin.castSucc ++ [Fin.last n])
      (by simp) (fun j => by simp; exact Or.inl ⟨j, ih j, rfl⟩) i with h
    exact h

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ n ih =>
    unfold finList
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact List.Pairwise.map Fin.castSucc (fun a b hne heq => hne (Fin.castSucc_inj.mp heq)) ih
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx
      simp only [List.mem_singleton] at hy
      rcases hx with ⟨a, _, rfl⟩
      rw [hy] at hxy
      have hv : a.val = n := congrArg Fin.val hxy
      omega

theorem listSum_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Nat) :
    listSum l1 f = listSum l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listSum, ih]
  | swap x y l => simp [listSum]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem listSum_indicator_unique {α : Type} {l : List α} (hnd : l.Nodup)
    (P : α → Prop) [DecidablePred P] (a : α) (ha : a ∈ l) (hPa : P a)
    (huniq : ∀ x ∈ l, P x → x = a) :
    listSum l (fun x => if P x then 1 else 0) = 1 := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hy_not_mem, hnd_ys⟩
    simp only [listSum]
    cases ha with
    | head =>
      have hrest : listSum ys (fun x => if P x then 1 else 0) = 0 := by
        have hz : listSum ys (fun _ => 0) = 0 := by rw [listSum_const]; simp
        have hEq : listSum ys (fun x => if P x then 1 else 0) = listSum ys (fun _ => 0) := by
          apply listSum_congr
          intro x hx
          have hnotP : ¬ P x := fun hPx =>
            hy_not_mem (by rw [← huniq x (List.Mem.tail a hx) hPx]; exact hx)
          simp [hnotP]
        exact hEq.trans hz
      simp [hPa, hrest]
    | tail _ htail =>
      have hnotPy : ¬ P y := fun hPy =>
        hy_not_mem (by rw [huniq y (List.Mem.head ys) hPy]; exact htail)
      have ih' := ih hnd_ys htail (fun x hx hPx => huniq x (List.Mem.tail y hx) hPx)
      simp [hnotPy, ih']

/-! Part 1: Exact Shared-Increment Collision Mass (S-00398) -/

/-- Extended Euclidean algorithm returning `(u, v)` with `a * u + b * v = gcd(a, b)`. -/
def extGcd (a b : Nat) : Int × Int :=
  if h : b = 0 then
    (1, 0)
  else
    let _ := h
    let res := extGcd b (a % b)
    (res.2, res.1 - ((a / b : Nat) : Int) * res.2)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  unfold extGcd
  split
  · rename_i hb
    subst hb
    simp [Nat.gcd_zero_right]
  · rename_i hb
    have ih := extGcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    rw [hgcd, ← ih]
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
      conv => lhs; rw [← hnat]
      exact (Int.natCast_add _ _).trans (by rw [Int.natCast_mul])
    dsimp only
    rw [Int.mul_sub]
    have hmul : (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).2) =
        ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 := by
      rw [Int.mul_assoc]
    rw [hmul]
    have hmul2 : (a : Int) * (extGcd b (a % b)).2 =
        ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 +
        ((a % b : Nat) : Int) * (extGcd b (a % b)).2 := by
      conv => lhs; rw [hdiv]
      rw [Int.add_mul]
    omega
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

/-- For prime `r` and `d` not divisible by `r`, there exists `inv : Int` with `(d * inv - 1) % r = 0`. -/
theorem exists_mod_inv_of_prime (r : Nat) (hr : IsPrime r) (d : Int)
    (hndvd : ¬ ((r : Int) ∣ d)) :
    ∃ inv : Int, (r : Int) ∣ (d * inv - 1) := by
  let a : Nat := d.natAbs
  have hg_dvd_r : Nat.gcd a r ∣ r := Nat.gcd_dvd_right a r
  have hg_one : Nat.gcd a r = 1 := by
    rcases hr.2 (Nat.gcd a r) hg_dvd_r with h1 | hr_eq
    · exact h1
    · exfalso
      have hdvd_a : r ∣ a := by rw [← hr_eq]; exact Nat.gcd_dvd_left a r
      have hdvd_d : (r : Int) ∣ d := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd_a)
      exact hndvd hdvd_d
  have hbez := extGcd_spec a r
  rw [hg_one] at hbez
  by_cases hd : 0 ≤ d
  · have ha_eq : (a : Int) = d := Int.natAbs_of_nonneg hd
    rw [ha_eq] at hbez
    refine ⟨(extGcd a r).1, -(extGcd a r).2, ?_⟩
    rw [Int.mul_neg]; omega
  · have ha_eq : (a : Int) = -d := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [ha_eq] at hbez
    refine ⟨-(extGcd a r).1, -(extGcd a r).2, ?_⟩
    rw [Int.mul_neg, Int.mul_neg]
    have hneg_mul : (-d) * (extGcd a r).1 = -(d * (extGcd a r).1) := Int.neg_mul d _
    omega

/-- For prime `r` and any `d` not divisible by `r` and any shift `s : Int`, the linear congruence
    `d * g + s ≡ 0 (mod r)` has a unique solution `g ∈ Fin r`. -/
theorem linear_congruence_count_eq_one (r : Nat) (hr : IsPrime r) (d s : Int)
    (hndvd : ¬ ((r : Int) ∣ d)) :
    listSum (finList r) (fun g => if (d * (g.val : Int) + s) % (r : Int) = 0 then 1 else 0) = 1 := by
  obtain ⟨inv, ⟨k, hk⟩⟩ := exists_mod_inv_of_prime r hr d hndvd
  have hrPos : 0 < r := by have := hr.1; omega
  have hrIntPos : (0 : Int) < (r : Int) := by omega
  let solInt : Int := ((-s) * inv) % (r : Int)
  have hsolLo : 0 ≤ solInt := Int.emod_nonneg _ (by omega)
  have hsolHi : solInt < (r : Int) := Int.emod_lt_of_pos _ hrIntPos
  let g0 : Fin r := ⟨solInt.toNat, by omega⟩
  have hg0Val : (g0.val : Int) = solInt := Int.toNat_of_nonneg hsolLo
  have hg0Sol : (d * (g0.val : Int) + s) % (r : Int) = 0 := by
    rw [hg0Val, ← Int.dvd_iff_emod_eq_zero]
    have hmod : (r : Int) ∣ (solInt - (-s) * inv) := by
      have hdm := Int.mul_ediv_add_emod ((-s) * inv) (r : Int)
      refine ⟨-((-s) * inv / (r : Int)), ?_⟩
      rw [Int.mul_neg]; omega
    rcases hmod with ⟨q, hq⟩
    refine ⟨d * q - s * k, ?_⟩
    have h1 : d * inv = 1 + (r : Int) * k := by omega
    have h2 : solInt = (-s) * inv + (r : Int) * q := by omega
    rw [h2]
    grind
  apply listSum_indicator_unique (nodup_finList r)
    (fun g : Fin r => (d * (g.val : Int) + s) % (r : Int) = 0) g0 (mem_finList g0) hg0Sol
  intro g _ hg
  have hdvd : (r : Int) ∣ (d * ((g.val : Int) - (g0.val : Int))) := by
    have h1 := Int.dvd_iff_emod_eq_zero.mpr hg
    have h2 := Int.dvd_iff_emod_eq_zero.mpr hg0Sol
    rcases h1 with ⟨m1, hm1⟩
    rcases h2 with ⟨m2, hm2⟩
    refine ⟨m1 - m2, ?_⟩
    grind
  have hdvdDiff : (r : Int) ∣ ((g.val : Int) - (g0.val : Int)) := by
    rcases hdvd with ⟨m, hm⟩
    refine ⟨inv * m - k * ((g.val : Int) - (g0.val : Int)), ?_⟩
    have h1 : d * inv = 1 + (r : Int) * k := by omega
    grind
  rcases hdvdDiff with ⟨t, ht⟩
  have hlt1 : (g.val : Int) < (r : Int) := by omega
  have hlt2 : (g0.val : Int) < (r : Int) := by omega
  have ht0 : t = 0 := by
    by_cases hpos : 0 < t
    · have hge : (r : Int) ≤ (r : Int) * t := by
        have h1 := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ t by omega) (by omega : (0 : Int) ≤ (r : Int))
        simpa using h1
      omega
    · by_cases hneg : t < 0
      · have hle : (r : Int) * t ≤ -(r : Int) := by
          have h1 := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (by omega : (0 : Int) ≤ (r : Int))
          simpa [Int.mul_neg] using h1
        omega
      · omega
  subst ht0
  apply Fin.ext
  omega

/-- All `k`-tuples of increments in `(Fin r)^k` represented as `List (List (Fin r))`. -/
def incTuples (r : Nat) : Nat → List (List (Fin r))
  | 0 => [[]]
  | k + 1 => (finList r).flatMap (fun g => (incTuples r k).map (g :: ·))

theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    listSum (l.flatMap g) f = listSum l (fun a => listSum (g a) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, listSum_append, listSum, ih]

theorem incTuples_length (r k : Nat) : (incTuples r k).length = r ^ k := by
  induction k with
  | zero => simp [incTuples]
  | succ k ih =>
    unfold incTuples
    have hlen : ∀ (l : List (Fin r)),
        (l.flatMap (fun g => (incTuples r k).map (g :: ·))).length = l.length * (incTuples r k).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihx =>
        simp [List.flatMap_cons, List.length_append, List.length_map, ihx, Nat.add_mul, Nat.add_comm]
    rw [hlen, finList_length, ih, Nat.pow_succ, Nat.mul_comm]

/-- Dot product of an integer coefficient vector `c : List Int` with an increment tuple `g : List (Fin r)`. -/
def vecDot {r : Nat} : List Int → List (Fin r) → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, g :: gs => a * (g.val : Int) + vecDot as gs

/-- Coordinatewise congruence mod `r` of two length-`k` integer vectors. -/
def vecModZero (r : Nat) : List Int → Prop
  | [] => True
  | a :: as => (r : Int) ∣ a ∧ vecModZero r as

theorem vecDot_mod_zero {r : Nat} (cs : List Int) (gs : List (Fin r))
    (hz : vecModZero r cs) :
    (vecDot cs gs) % (r : Int) = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  induction cs generalizing gs with
  | nil => simp [vecDot]
  | cons a as ih =>
    cases gs with
    | nil => simp [vecDot]
    | cons g gs =>
      rcases hz with ⟨ha, has⟩
      simp only [vecDot]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left ha) (ih gs has)

/-- Exact collision count over all `r^k` increment tuples for a difference vector `ds` of length `k`:
    - If `ds ≡ 0 (mod r)` coordinatewise: all `r^k` increment tuples collide.
    - If `ds ≢ 0 (mod r)` in at least one coordinate: exactly `r^(k-1)` increment tuples collide. -/
theorem tuple_linear_collision_count (r : Nat) (hr : IsPrime r) :
    ∀ (k : Nat) (ds : List Int), ds.length = k →
      ∀ (s : Int),
        (vecModZero r ds → s % (r : Int) = 0 →
          listSum (incTuples r k) (fun gs => if (vecDot ds gs + s) % (r : Int) = 0 then 1 else 0) = r ^ k) ∧
        (¬ vecModZero r ds →
          listSum (incTuples r k) (fun gs => if (vecDot ds gs + s) % (r : Int) = 0 then 1 else 0) = r ^ (k - 1)) := by
  intro k
  induction k with
  | zero =>
    intro ds hlen s
    cases ds with
    | nil =>
      refine ⟨?_, ?_⟩
      · intro _ hs; simp [incTuples, listSum, vecDot, hs]
      · intro hnot; exact absurd trivial hnot
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro ds hlen s
    cases ds with
    | nil => simp at hlen
    | cons d rest =>
      have hrestLen : rest.length = k := by simp at hlen; exact hlen
      refine ⟨?_, ?_⟩
      · intro hz hs
        have hall : ∀ gs ∈ incTuples r (k + 1),
            (if (vecDot (d :: rest) gs + s) % (r : Int) = 0 then 1 else 0) = 1 := by
          intro gs _
          have hdot := vecDot_mod_zero (d :: rest) gs hz
          have hsum : (vecDot (d :: rest) gs + s) % (r : Int) = 0 := by
            rw [Int.add_emod, hdot, hs]; simp
          simp [hsum]
        rw [listSum_congr hall, listSum_const, incTuples_length, Nat.mul_one]
      · intro hnot
        unfold incTuples
        rw [listSum_flatMap]
        by_cases hd : (r : Int) ∣ d
        · have hrestNot : ¬ vecModZero r rest := fun hrz => hnot ⟨hd, hrz⟩
          have heach : ∀ g ∈ finList r,
              listSum ((incTuples r k).map (g :: ·))
                (fun gs => if (vecDot (d :: rest) gs + s) % (r : Int) = 0 then 1 else 0) = r ^ (k - 1) := by
            intro g _
            rw [listSum_map]
            have hcongr : ∀ gs ∈ incTuples r k,
                (if (vecDot (d :: rest) (g :: gs) + s) % (r : Int) = 0 then 1 else 0) =
                  (if (vecDot rest gs + (d * (g.val : Int) + s)) % (r : Int) = 0 then 1 else 0) := by
              intro gs _
              have heq : vecDot (d :: rest) (g :: gs) + s = vecDot rest gs + (d * (g.val : Int) + s) := by
                simp only [vecDot]; omega
              rw [heq]
            rw [listSum_congr hcongr]
            exact (ih rest hrestLen (d * (g.val : Int) + s)).2 hrestNot
          rw [listSum_congr heach, listSum_const, finList_length]
          cases k with
          | zero =>
            cases rest with
            | nil => exact absurd trivial hrestNot
            | cons _ _ => simp at hrestLen
          | succ m =>
            have h1 : m + 1 - 1 = m := by omega
            have h2 : m + 1 + 1 - 1 = m + 1 := by omega
            rw [h1, h2, Nat.pow_succ, Nat.mul_comm]
        · -- d is not divisible by r: swap sum to fix gs first, then g has unique solution!
          have hmap : ∀ g ∈ finList r,
              listSum ((incTuples r k).map (g :: ·))
                (fun gs => if (vecDot (d :: rest) gs + s) % (r : Int) = 0 then 1 else 0) =
                listSum (incTuples r k)
                  (fun gs => if (d * (g.val : Int) + (vecDot rest gs + s)) % (r : Int) = 0 then 1 else 0) := by
            intro g _
            rw [listSum_map]
            apply listSum_congr
            intro gs _
            have heq : vecDot (d :: rest) (g :: gs) + s = d * (g.val : Int) + (vecDot rest gs + s) := by
              simp only [vecDot]; omega
            rw [heq]
          rw [listSum_congr hmap, listSum_swap]
          have heach : ∀ gs ∈ incTuples r k,
              listSum (finList r)
                (fun g => if (d * (g.val : Int) + (vecDot rest gs + s)) % (r : Int) = 0 then 1 else 0) = 1 :=
            fun gs _ => linear_congruence_count_eq_one r hr d (vecDot rest gs + s) hd
          rw [listSum_congr heach, listSum_const, incTuples_length, Nat.mul_one]
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub]

/-- Elementwise difference of two integer lists. -/
def vecSub : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a - b) :: vecSub as bs

theorem vecSub_length (u v : List Int) (h : u.length = v.length) :
    (vecSub u v).length = u.length := by
  induction u generalizing v with
  | nil => simp [vecSub]
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs => simp [vecSub, ih bs (by simp at h; exact h)]

theorem vecDot_sub {r : Nat} (u v : List Int) (gs : List (Fin r))
    (huv : u.length = v.length) :
    vecDot (vecSub u v) gs = vecDot u gs - vecDot v gs := by
  induction u generalizing v gs with
  | nil =>
    cases v with
    | nil => simp [vecSub, vecDot]
    | cons _ _ => simp at huv
  | cons a as ih =>
    cases v with
    | nil => simp at huv
    | cons b bs =>
      cases gs with
      | nil => simp [vecSub, vecDot]
      | cons g gs =>
        simp only [vecSub, vecDot]
        have hlen : as.length = bs.length := by simp at huv; exact huv
        rw [ih bs gs hlen, Int.sub_mul]
        omega

/-- Decidable check for coordinatewise divisibility by `r`. -/
def vecModZeroBool (r : Nat) : List Int → Bool
  | [] => true
  | a :: as => (a % (r : Int) == 0) && vecModZeroBool r as

theorem vecModZeroBool_eq_true_iff (r : Nat) (ds : List Int) :
    vecModZeroBool r ds = true ↔ vecModZero r ds := by
  induction ds with
  | nil => simp [vecModZeroBool, vecModZero]
  | cons a as ih =>
    simp only [vecModZeroBool, vecModZero, Bool.and_eq_true, beq_iff_eq,
      ← Int.dvd_iff_emod_eq_zero, ih]

/-- Theorem 1 (Exact Shared-Increment Collision Mass Identity, S-00398):
    For any prime `r`, `k >= 1` shared uniform increments `g ∈ (Z/rZ)^k`, and any finite
    weighted collection of coefficient vectors `entries : List (Nat × List Int)` (each of length `k`,
    with total weight `W = ∑ w_i` and coefficient-collision weight `Q = ∑_{u ≡ v mod r} w_u * w_v`),
    the total endpoint collision mass summed over all `r^k` increment tuples and all pairs `(u, v)`
    equals `Q * r^k + (W^2 - Q) * r^(k - 1)`, equivalently:
      `r * totalCollisionMass = r^k * (W^2 + (r - 1) * Q)`
    (i.e. averaged collision probability `= 1/r + (1 - 1/r) * q` where `q = Q / W^2`). -/
theorem shared_increment_collision_mass
    (r k : Nat) (hr : IsPrime r) (hk : 1 ≤ k)
    (entries : List (Nat × List Int))
    (hlen : ∀ e ∈ entries, e.2.length = k) :
    let W := listSum entries (fun e => e.1)
    let Q := listSum entries (fun e1 =>
      listSum entries (fun e2 =>
        if vecModZeroBool r (vecSub e1.2 e2.2) then e1.1 * e2.1 else 0))
    let totalMass := listSum (incTuples r k) (fun gs =>
      listSum entries (fun e1 =>
        listSum entries (fun e2 =>
          if (vecDot e1.2 gs - vecDot e2.2 gs) % (r : Int) = 0 then e1.1 * e2.1 else 0)))
    Q ≤ W * W ∧
      totalMass = Q * r ^ k + (W * W - Q) * r ^ (k - 1) ∧
      r * totalMass = r ^ k * (W * W + (r - 1) * Q) := by
  intro W Q totalMass
  have hW2 : W * W = listSum entries (fun e1 => listSum entries (fun e2 => e1.1 * e2.1)) := by
    have h1 : ∀ e1 : Nat × List Int,
        listSum entries (fun e2 => e1.1 * e2.1) = e1.1 * W := fun e1 => listSum_mul_left entries e1.1 _
    rw [listSum_congr (fun e1 _ => h1 e1), listSum_mul_right]
  let P := listSum entries (fun e1 =>
    listSum entries (fun e2 =>
      if vecModZeroBool r (vecSub e1.2 e2.2) then 0 else e1.1 * e2.1))
  have hQP : Q + P = W * W := by
    rw [hW2]
    change listSum entries (fun e1 =>
        listSum entries (fun e2 => if vecModZeroBool r (vecSub e1.2 e2.2) then e1.1 * e2.1 else 0)) +
      listSum entries (fun e1 =>
        listSum entries (fun e2 => if vecModZeroBool r (vecSub e1.2 e2.2) then 0 else e1.1 * e2.1)) =
      listSum entries (fun e1 => listSum entries (fun e2 => e1.1 * e2.1))
    rw [← listSum_add]
    apply listSum_congr
    intro e1 _
    rw [← listSum_add]
    apply listSum_congr
    intro e2 _
    cases vecModZeroBool r (vecSub e1.2 e2.2) <;> simp
  have hQle : Q ≤ W * W := by omega
  have hPeq : P = W * W - Q := by omega
  have hMass : totalMass = Q * r ^ k + P * r ^ (k - 1) := by
    change listSum (incTuples r k) (fun gs =>
      listSum entries (fun e1 =>
        listSum entries (fun e2 =>
          if (vecDot e1.2 gs - vecDot e2.2 gs) % (r : Int) = 0 then e1.1 * e2.1 else 0))) =
      Q * r ^ k + P * r ^ (k - 1)
    rw [listSum_swap]
    have hinner : ∀ e1 ∈ entries,
        listSum (incTuples r k) (fun gs =>
          listSum entries (fun e2 =>
            if (vecDot e1.2 gs - vecDot e2.2 gs) % (r : Int) = 0 then e1.1 * e2.1 else 0)) =
        listSum entries (fun e2 =>
          (if vecModZeroBool r (vecSub e1.2 e2.2) then e1.1 * e2.1 else 0) * r ^ k +
          (if vecModZeroBool r (vecSub e1.2 e2.2) then 0 else e1.1 * e2.1) * r ^ (k - 1)) := by
      intro e1 he1
      rw [listSum_swap]
      apply listSum_congr
      intro e2 he2
      have hlen1 : e1.2.length = k := hlen e1 he1
      have hlen2 : e2.2.length = k := hlen e2 he2
      have hsubLen : (vecSub e1.2 e2.2).length = k := by
        rw [vecSub_length e1.2 e2.2 (by omega), hlen1]
      have hrew : ∀ gs ∈ incTuples r k,
          (if (vecDot e1.2 gs - vecDot e2.2 gs) % (r : Int) = 0 then e1.1 * e2.1 else 0) =
            (e1.1 * e2.1) * (if (vecDot (vecSub e1.2 e2.2) gs + 0) % (r : Int) = 0 then 1 else 0) := by
        intro gs _
        have hdot := vecDot_sub e1.2 e2.2 gs (by omega)
        rw [← hdot, Int.add_zero]
        split <;> simp
      rw [listSum_congr hrew, listSum_mul_left]
      have hcnt := tuple_linear_collision_count r hr k (vecSub e1.2 e2.2) hsubLen 0
      cases hbool : vecModZeroBool r (vecSub e1.2 e2.2) with
      | true =>
        have hz : vecModZero r (vecSub e1.2 e2.2) :=
          (vecModZeroBool_eq_true_iff r (vecSub e1.2 e2.2)).mp hbool
        rw [hcnt.1 hz (by simp)]
        simp
      | false =>
        have hnz : ¬ vecModZero r (vecSub e1.2 e2.2) := by
          intro hz
          have ht := (vecModZeroBool_eq_true_iff r (vecSub e1.2 e2.2)).mpr hz
          rw [hbool] at ht; cases ht
        rw [hcnt.2 hnz]
        simp
    rw [listSum_congr hinner, listSum_congr (fun e1 _ => listSum_add entries _ _), listSum_add]
    have hQterm : listSum entries (fun e1 =>
        listSum entries (fun e2 =>
          (if vecModZeroBool r (vecSub e1.2 e2.2) then e1.1 * e2.1 else 0) * r ^ k)) = Q * r ^ k := by
      rw [listSum_congr (fun e1 _ => listSum_mul_right entries (r ^ k) _), listSum_mul_right]
    have hPterm : listSum entries (fun e1 =>
        listSum entries (fun e2 =>
          (if vecModZeroBool r (vecSub e1.2 e2.2) then 0 else e1.1 * e2.1) * r ^ (k - 1))) = P * r ^ (k - 1) := by
      rw [listSum_congr (fun e1 _ => listSum_mul_right entries (r ^ (k - 1)) _), listSum_mul_right]
    rw [hQterm, hPterm]
  rw [hPeq] at hMass
  refine ⟨hQle, hMass, ?_⟩
  rw [hMass, Nat.mul_add]
  have hpow : r * r ^ (k - 1) = r ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv => rhs; rw [hk1, Nat.pow_succ, Nat.mul_comm]
  have hterm2 : r * ((W * W - Q) * r ^ (k - 1)) = r ^ k * (W * W - Q) := by
    calc r * ((W * W - Q) * r ^ (k - 1))
        = (W * W - Q) * (r * r ^ (k - 1)) := by rw [Nat.mul_left_comm]
      _ = (W * W - Q) * r ^ k := by rw [hpow]
      _ = r ^ k * (W * W - Q) := by rw [Nat.mul_comm]
  have hterm1 : r * (Q * r ^ k) = r ^ k * (r * Q) := by
    calc r * (Q * r ^ k) = (r * Q) * r ^ k := by rw [Nat.mul_assoc]
      _ = r ^ k * (r * Q) := by rw [Nat.mul_comm]
  rw [hterm1, hterm2, ← Nat.mul_add]
  have hr1 : 1 ≤ r := by have := hr.1; omega
  have hcomb : r * Q + (W * W - Q) = W * W + (r - 1) * Q := by
    have hsub : r * Q = (r - 1) * Q + Q := by
      conv => lhs; rw [show r = (r - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hcomb]

/-! Part 2: Distribution-Free Support-Size Total-Variation Lower Bound (S-00354) -/

/-- Absolute difference `|a - b|` on `Nat`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

theorem natAbsDiff_ge_sub (a b : Nat) : a - b ≤ natAbsDiff a b := by
  unfold natAbsDiff; split <;> omega

theorem natAbsDiff_zero_left (b : Nat) : natAbsDiff 0 b = b := by
  unfold natAbsDiff; split <;> omega

/-- Scaled `L_1` distance `∑_{i ∈ Fin r} |r * mu(i) - W| = 2 * r * W * TV(mu, U)`. -/
def l1Scaled (r : Nat) (mu : Fin r → Nat) (W : Nat) : Nat :=
  listSum (finList r) (fun i => natAbsDiff (r * mu i) W)

/-- Support size `|{i ∈ Fin r : inSupp i = true}|`. -/
def suppSize (r : Nat) (inSupp : Fin r → Bool) : Nat :=
  listSum (finList r) (fun i => if inSupp i then 1 else 0)

theorem listSum_absDiff_ge {α : Type} (l : List α) (f g : α → Nat) :
    listSum l f - listSum l g ≤ listSum l (fun x => natAbsDiff (f x) (g x)) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    have hx := natAbsDiff_ge_sub (f x) (g x)
    omega

/-- Theorem 2 (Distribution-Free Support-Size Total-Variation Lower Bound, S-00354):
    For any finite set `Fin r`, any discrete distribution `mu : Fin r → Nat` with total weight
    `W = ∑ mu(i)`, and any support indicator `inSupp : Fin r → Bool` with `inSupp i = false → mu i = 0`
    and `suppSize r inSupp ≤ M ≤ r`:
      `l1Scaled r mu W ≥ 2 * (r - M) * W`
    (equivalently `TV(mu, U) = l1Scaled / (2 * r * W) ≥ 1 - M / r`). -/
theorem support_tv_lower_bound
    (r W M : Nat) (mu : Fin r → Nat) (inSupp : Fin r → Bool)
    (hW : listSum (finList r) mu = W)
    (hSupp : ∀ i : Fin r, inSupp i = false → mu i = 0)
    (hM : suppSize r inSupp ≤ M) :
    2 * (r - M) * W ≤ l1Scaled r mu W := by
  let M0 := suppSize r inSupp
  have hM0_le_r : M0 ≤ r := by
    have h1 : ∀ i : Fin r, (if inSupp i then 1 else 0) ≤ 1 := fun i => by cases inSupp i <;> decide
    have hsum : ∀ l : List (Fin r), listSum l (fun i => if inSupp i then 1 else 0) ≤ l.length := by
      intro l
      induction l with
      | nil => simp [listSum]
      | cons x xs ih =>
        simp only [listSum, List.length_cons]
        have hx := h1 x
        omega
    have := hsum (finList r)
    rw [finList_length] at this
    exact this
  -- Split l1Scaled into inside-support and outside-support contributions
  have hsplit : l1Scaled r mu W =
      listSum (finList r) (fun i => if inSupp i then natAbsDiff (r * mu i) W else 0) +
      listSum (finList r) (fun i => if inSupp i then 0 else natAbsDiff (r * mu i) W) := by
    unfold l1Scaled
    rw [← listSum_add]
    apply listSum_congr
    intro i _
    cases inSupp i <;> simp
  -- Outside-support contribution equals (r - M0) * W
  have hout : listSum (finList r) (fun i => if inSupp i then 0 else natAbsDiff (r * mu i) W) =
      (r - M0) * W := by
    have hcongr : ∀ i ∈ finList r,
        (if inSupp i then 0 else natAbsDiff (r * mu i) W) =
          (if inSupp i then 0 else 1) * W := by
      intro i _
      cases hs : inSupp i with
      | true => simp
      | false =>
        have hmu0 : mu i = 0 := hSupp i hs
        simp [hmu0, natAbsDiff_zero_left]
    rw [listSum_congr hcongr, listSum_mul_right]
    have hcomp : M0 + listSum (finList r) (fun i => if inSupp i then 0 else 1) = r := by
      change listSum (finList r) (fun i => if inSupp i then 1 else 0) +
        listSum (finList r) (fun i => if inSupp i then 0 else 1) = r
      rw [← listSum_add]
      have h1 : ∀ i ∈ finList r,
          (if inSupp i then 1 else 0) + (if inSupp i then 0 else 1) = 1 := by
        intro i _; cases inSupp i <;> simp
      rw [listSum_congr h1, listSum_const, finList_length, Nat.mul_one]
    have hcnt : listSum (finList r) (fun i => if inSupp i then 0 else 1) = r - M0 := by omega
    rw [hcnt]
  -- Inside-support contribution >= r * W - M0 * W = (r - M0) * W
  have hin : (r - M0) * W ≤
      listSum (finList r) (fun i => if inSupp i then natAbsDiff (r * mu i) W else 0) := by
    have hmuSum : listSum (finList r) (fun i => if inSupp i then r * mu i else 0) = r * W := by
      have hcongr : ∀ i ∈ finList r,
          (if inSupp i then r * mu i else 0) = r * mu i := by
        intro i _
        cases hs : inSupp i with
        | true => simp
        | false => simp [hSupp i hs]
      rw [listSum_congr hcongr, listSum_mul_left, hW]
    have hWSum : listSum (finList r) (fun i => if inSupp i then W else 0) = M0 * W := by
      have hcongr : ∀ i ∈ finList r,
          (if inSupp i then W else 0) = (if inSupp i then 1 else 0) * W := by
        intro i _; cases inSupp i <;> simp
      rw [listSum_congr hcongr, listSum_mul_right]; rfl
    have htri := listSum_absDiff_ge (finList r)
      (fun i => if inSupp i then r * mu i else 0)
      (fun i => if inSupp i then W else 0)
    have habs : listSum (finList r) (fun i =>
        natAbsDiff (if inSupp i then r * mu i else 0) (if inSupp i then W else 0)) =
      listSum (finList r) (fun i => if inSupp i then natAbsDiff (r * mu i) W else 0) := by
      apply listSum_congr
      intro i _
      cases inSupp i <;> simp [natAbsDiff]
    rw [hmuSum, hWSum, habs] at htri
    rw [Nat.sub_mul]
    exact htri
  have hmono : (r - M) * W ≤ (r - M0) * W := Nat.mul_le_mul_right W (by omega)
  have h2 : 2 * (r - M) * W = (r - M) * W + (r - M) * W := by
    rw [Nat.mul_assoc, Nat.two_mul]
  rw [hsplit, hout, h2]
  omega

/-- Sharpness of the support-size TV bound: for the uniform distribution on `{0, ..., M - 1}`
    inside `Fin r` (`M ≤ r`), `l1Scaled r mu M = 2 * (r - M) * M` identically. -/
theorem support_tv_sharp (r M : Nat) (hMr : M ≤ r) :
    let mu : Fin r → Nat := fun i => if i.val < M then 1 else 0
    l1Scaled r mu M = 2 * (r - M) * M := by
  intro mu
  unfold l1Scaled
  have hcnt : listSum (finList r) (fun i : Fin r => if i.val < M then 1 else 0) = M := by
    have hgen : ∀ (n m : Nat), m ≤ n →
        listSum (finList n) (fun i : Fin n => if i.val < m then 1 else 0) = m := by
      intro n
      induction n with
      | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0; rfl
      | succ n ih =>
        intro m hm
        unfold finList
        rw [listSum_append, listSum_map]
        simp only [listSum, Nat.add_zero, Fin.val_castSucc, Fin.val_last]
        by_cases hmn : m ≤ n
        · have hnot : ¬ (n < m) := by omega
          simp [hnot, ih m hmn]
        · have hmeq : m = n + 1 := by omega
          subst hmeq
          have hlt : n < n + 1 := by omega
          have hall : ∀ i ∈ finList n, (if i.val < n + 1 then 1 else 0) = 1 := by
            intro i _; have := i.isLt; simp [show i.val < n + 1 by omega]
          rw [listSum_congr hall, listSum_const, finList_length]
          simp [hlt]
    exact hgen r M hMr
  have hcongr : ∀ i ∈ finList r,
      natAbsDiff (r * mu i) M = (if i.val < M then 1 else 0) * (r - M) + (if i.val < M then 0 else 1) * M := by
    intro i _
    dsimp only [mu]
    split
    · unfold natAbsDiff; simp [hMr]
    · unfold natAbsDiff; simp only [Nat.mul_zero]; split <;> omega
  rw [listSum_congr hcongr, listSum_add, listSum_mul_right, listSum_mul_right, hcnt]
  have hcomp : M + listSum (finList r) (fun i : Fin r => if i.val < M then 0 else 1) = r := by
    have hsum1 : listSum (finList r) (fun i : Fin r => if i.val < M then 1 else 0) +
        listSum (finList r) (fun i : Fin r => if i.val < M then 0 else 1) = r := by
      rw [← listSum_add]
      have h1 : ∀ i ∈ finList r, (if i.val < M then 1 else 0) + (if i.val < M then 0 else 1) = 1 := by
        intro i _; split <;> simp
      rw [listSum_congr h1, listSum_const, finList_length, Nat.mul_one]
    omega
  have hrest : listSum (finList r) (fun i : Fin r => if i.val < M then 0 else 1) = r - M := by omega
  rw [hrest, Nat.mul_comm M (r - M), ← Nat.two_mul, ← Nat.mul_assoc]

end WalkConcentrationBounds
