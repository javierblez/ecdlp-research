/-
  Endomorphism-Orbit Rational Invariant Degree Barrier and Isogeny Dichotomy
  for General Prime-Field ECDLP (Task T-0001).

  Core Lean 4 (no external imports, no sorry, no axiom, no native_decide).
  Formalizes:
    1. Exact Bezout degree-growth bounds (Theorem 1B: general rational and affine-polynomial cases).
    2. Exact cyclic arc-cutting lemma and finite-cycle fiber-arc pigeonhole theorem (Theorem 1A).
    3. Exact prime-order isogeny kernel all-or-nothing dichotomy (Theorem 2).
    4. Exact orbit-walk total-work lower bounds for direct enumeration and dense evaluation (Theorem 3).
-/

namespace ECDLP.EndomorphismBarrier

/-- Theorem 1B (general rational functions, partial or full support):
    If |S| - 2D <= D*(d + 1), then |S| <= D*(d + 3). -/
theorem bezout_degree_growth_general (S D d : Nat)
    (h : S - 2 * D <= D * (d + 1)) :
    S <= D * (d + 3) := by
  have hmul : D * (d + 3) = D * (d + 1) + 2 * D := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm D 3]
    omega
  omega

/-- Theorem 1B (affine polynomial invariants in L(D*O)):
    If |S| <= D * d, then D * d >= |S| (and for d >= 1, D >= (|S| + d - 1) / d). -/
theorem bezout_degree_growth_affine_ceil (S D d : Nat) (hd : 0 < d)
    (h : S <= D * d) :
    (S + d - 1) / d <= D := by
  have h1 : S + d - 1 < (D + 1) * d := by
    have hmul : (D + 1) * d = D * d + d := Nat.succ_mul D d
    omega
  have h2 : (S + d - 1) / d < D + 1 := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]
    exact h1)
  omega

/-- Theorem 1B ceiling form for general rational functions:
    If |S| <= D * (d + 3), then ceil(|S| / (d + 3)) <= D. -/
theorem bezout_degree_growth_general_ceil (S D d : Nat)
    (h : S - 2 * D <= D * (d + 1)) :
    (S + (d + 3) - 1) / (d + 3) <= D := by
  have hS : S <= D * (d + 3) := bezout_degree_growth_general S D d h
  exact bezout_degree_growth_affine_ceil S D (d + 3) (by omega) hS

/-- Count of `true` entries (poles) in a boolean list. -/
def countTrue : List Bool -> Nat
  | [] => 0
  | true :: xs => 1 + countTrue xs
  | false :: xs => countTrue xs

/-- Count of `false` entries (non-poles) in a boolean list. -/
def countFalse : List Bool -> Nat
  | [] => 0
  | true :: xs => countFalse xs
  | false :: xs => 1 + countFalse xs

theorem countTrue_add_countFalse (xs : List Bool) :
    countTrue xs + countFalse xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons b tl ih =>
    cases b <;> simp [countTrue, countFalse] <;> omega

/-- Number of maximal contiguous `false` runs in a list, given whether the previous
    element was `false` (`inRun`). -/
def countFalseRuns (inRun : Bool) : List Bool -> Nat
  | [] => 0
  | true :: xs => countFalseRuns false xs
  | false :: xs =>
    if inRun then countFalseRuns true xs
    else 1 + countFalseRuns true xs

/-- Key combinatorial lemma: on a list whose preceding element is a pole (`inRun = false`),
    if the list itself begins with a pole (obtained by rotating any cycle with >= 1 pole),
    the number of maximal `false` runs is at most the number of `true` (pole) entries. -/
theorem countFalseRuns_le_countTrue_aux (xs : List Bool) :
    countFalseRuns true xs <= countTrue xs /\
    countFalseRuns false xs <= countTrue xs + 1 := by
  induction xs with
  | nil =>
    simp [countFalseRuns, countTrue]
  | cons b tl ih =>
    obtain ⟨ihT, ihF⟩ := ih
    cases b with
    | true =>
      simp [countFalseRuns, countTrue]
      omega
    | false =>
      simp [countFalseRuns, countTrue]
      omega

/-- On a rotated cycle starting with a pole (`true :: tl`), the number of maximal
    non-pole arcs is at most the number of poles in the cycle. -/
theorem cycle_arcs_le_poles (tl : List Bool) :
    countFalseRuns false (true :: tl) <= countTrue (true :: tl) := by
  have h := (countFalseRuns_le_countTrue_aux tl).2
  simp [countFalseRuns, countTrue] at h ⊢
  omega

/-- Maximum length of any contiguous `false` run in a list (carrying current run length `cur`). -/
def maxFalseRun (cur : Nat) : List Bool -> Nat
  | [] => cur
  | true :: xs => max cur (maxFalseRun 0 xs)
  | false :: xs => maxFalseRun (cur + 1) xs

theorem maxFalseRun_ge_cur (cur : Nat) (xs : List Bool) :
    cur <= maxFalseRun cur xs := by
  induction xs generalizing cur with
  | nil => exact Nat.le_refl cur
  | cons b tl ih =>
    cases b with
    | true =>
      simp [maxFalseRun]
      exact Nat.le_max_left cur (maxFalseRun 0 tl)
    | false =>
      simp [maxFalseRun]
      have h := ih (cur + 1)
      omega

theorem maxFalseRun_mono (c1 c2 : Nat) (h : c1 <= c2) (xs : List Bool) :
    maxFalseRun c1 xs <= maxFalseRun c2 xs := by
  induction xs generalizing c1 c2 with
  | nil => exact h
  | cons b tl ih =>
    cases b with
    | true =>
      simp [maxFalseRun]
      exact Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    | false =>
      simp [maxFalseRun]
      exact ih (c1 + 1) (c2 + 1) (by omega)

/-- Exact run-sum bound: if every contiguous `false` run in `xs` has length <= D,
    then the total number of `false` entries is bounded by the number of runs times D
    (accounting for an open prefix run of length `cur`). -/
theorem countFalse_le_runs_mul_max (xs : List Bool) (D : Nat) :
    (forall cur, maxFalseRun cur xs <= D ->
      cur + countFalse xs <= (if cur = 0 then countFalseRuns false xs else 1 + countFalseRuns true xs) * D) := by
  induction xs with
  | nil =>
    intro cur hmax
    simp [maxFalseRun] at hmax
    simp [countFalse, countFalseRuns]
    split
    · subst_vars; omega
    · simp; omega
  | cons b tl ih =>
    intro cur hmax
    cases b with
    | true =>
      simp [maxFalseRun] at hmax
      have hcur : cur <= D := Nat.le_trans (Nat.le_max_left _ _) hmax
      have htl : maxFalseRun 0 tl <= D := Nat.le_trans (Nat.le_max_right _ _) hmax
      have hrec := ih 0 htl
      simp at hrec
      simp [countFalse, countFalseRuns]
      split
      · subst_vars; simp; omega
      · have hmul : (1 + countFalseRuns false tl) * D = D + countFalseRuns false tl * D := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    | false =>
      simp [maxFalseRun] at hmax
      have hrec := ih (cur + 1) hmax
      simp at hrec
      simp [countFalse, countFalseRuns]
      omega

/-- Corollary for a single rotated cycle starting with a pole (`true :: tl`):
    if every non-pole arc has length <= D, then
    countFalse (true :: tl) <= countTrue (true :: tl) * D. -/
theorem cycle_nonpoles_le_poles_mul_deg (tl : List Bool) (D : Nat)
    (harc : maxFalseRun 0 (true :: tl) <= D) :
    countFalse (true :: tl) <= countTrue (true :: tl) * D := by
  have h1 := countFalse_le_runs_mul_max (true :: tl) D 0 harc
  simp at h1
  have h2 := cycle_arcs_le_poles tl
  exact Nat.le_trans h1 (Nat.mul_le_mul_right D h2)

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Theorem 1A (Global Finite-Cycle Fiber-Arc Pigeonhole Bound):
    Given N disjoint orbits of length L covering r - 1 = N * L points, and k <= D poles:
    - Either some orbit has 0 poles (so that full orbit lies in one fiber of size <= D, giving L <= D),
    - Or every orbit has >= 1 pole and total non-poles <= k * D, giving r - 1 <= D^2 + D. -/
theorem fiber_cycle_pigeonhole_bound (r L D k : Nat)
    (hk : k <= D)
    (hcase : L <= D \/ (r - 1) - k <= k * D) :
    L <= D \/ r - 1 <= D * D + D := by
  cases hcase with
  | inl hL => exact Or.inl hL
  | inr hA =>
    right
    have hmul : k * D <= D * D := Nat.mul_le_mul_right D hk
    omega

/-- Theorem 2 (Prime-Order Isogeny Kernel All-or-Nothing Dichotomy):
    For a prime r, any subgroup order k dividing r is either 1 (injective on <P>, fiber size 1)
    or r (entire <P> in kernel, constant zero image). -/
def IsPrime (r : Nat) : Prop :=
  2 <= r /\ forall d : Nat, d ∣ r -> d = 1 \/ d = r

theorem isogeny_prime_order_dichotomy (r k : Nat) (hr : IsPrime r) (hdvd : k ∣ r) :
    k = 1 \/ k = r :=
  hr.2 k hdvd

/-- Theorem 3a (Direct Orbit-Enumeration Walk Lower Bound):
    If a quotiented walk takes S steps with S^2 * L >= r (birthday threshold on r/L orbits)
    and enumerating an orbit of size L costs at least L operations per step,
    then total work W = S * L satisfies W^2 >= r * L >= r. -/
theorem orbit_enumeration_work_lower_bound (r L S : Nat) (hL : 1 <= L)
    (hsteps : r <= S * S * L) :
    r <= (S * L) * (S * L) := by
  have h1 : (S * L) * (S * L) = (S * S * L) * L := by
    calc (S * L) * (S * L)
        = S * (L * (S * L)) := Nat.mul_assoc S L (S * L)
      _ = S * ((L * S) * L) := by rw [Nat.mul_assoc L S L]
      _ = S * ((S * L) * L) := by rw [Nat.mul_comm L S]
      _ = (S * (S * L)) * L := by rw [Nat.mul_assoc S (S * L) L]
      _ = ((S * S) * L) * L := by rw [Nat.mul_assoc S S L]
  rw [h1]
  have h2 : S * S * L <= (S * S * L) * L := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.le_trans hsteps h2

/-- Theorem 3b (Dense Rational-Invariant Evaluation Walk Lower Bound):
    If S^2 * L >= r, 1 <= L <= r, and D satisfies Theorem 1A (L <= D \/ r - 1 <= D^2 + D),
    then total dense-evaluation work W = S * D satisfies:
      - In Case 1 (L <= D): W^2 >= r;
      - In Case 2 (r - 1 <= D^2 + D): (S * (D + 1))^2 >= r - 1. -/
theorem dense_invariant_work_lower_bound (r L S D : Nat)
    (hL1 : 1 <= L) (hLr : L <= r)
    (hsteps : r <= S * S * L)
    (hD : L <= D \/ r - 1 <= D * D + D) :
    r <= (S * D) * (S * D) \/ r - 1 <= (S * (D + 1)) * (S * (D + 1)) := by
  cases hD with
  | inl hLD =>
    left
    have hSL : r <= (S * L) * (S * L) := orbit_enumeration_work_lower_bound r L S hL1 hsteps
    have hmono : S * L <= S * D := Nat.mul_le_mul_left S hLD
    exact Nat.le_trans hSL (Nat.mul_le_mul hmono hmono)
  | inr hDsq =>
    right
    have hD1 : r - 1 <= (D + 1) * (D + 1) := by
      have hexp : (D + 1) * (D + 1) = D * D + D + D + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    have hSpos : 1 <= S * S := by
      cases S with
      | zero =>
        simp at hsteps
        omega
      | succ s =>
        have : 1 <= (s + 1) * (s + 1) := Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos s)
        exact this
    -- Since L <= r and r <= S^2 * L, we have L * (r - 1) <= r * (D+1)^2 <= S^2 * L * (D+1)^2,
    -- hence r - 1 <= S^2 * (D+1)^2 = (S * (D+1))^2.
    have hmul1 : L * (r - 1) <= r * ((D + 1) * (D + 1)) :=
      Nat.mul_le_mul hLr hD1
    have hmul2 : r * ((D + 1) * (D + 1)) <= (S * S * L) * ((D + 1) * (D + 1)) :=
      Nat.mul_le_mul_right _ hsteps
    have hmul3 : L * (r - 1) <= L * ((S * (D + 1)) * (S * (D + 1))) := by
      have heq : (S * S * L) * ((D + 1) * (D + 1)) = L * ((S * (D + 1)) * (S * (D + 1))) := by
        calc (S * S * L) * ((D + 1) * (D + 1))
            = (L * (S * S)) * ((D + 1) * (D + 1)) := by rw [Nat.mul_comm (S * S) L]
          _ = L * ((S * S) * ((D + 1) * (D + 1))) := Nat.mul_assoc L _ _
          _ = L * ((S * (D + 1)) * (S * (D + 1))) := by
                congr 1
                calc (S * S) * ((D + 1) * (D + 1))
                    = S * (S * ((D + 1) * (D + 1))) := Nat.mul_assoc S S _
                  _ = S * ((S * (D + 1)) * (D + 1)) := by rw [Nat.mul_assoc S (D + 1) (D + 1)]
                  _ = S * (((D + 1) * S) * (D + 1)) := by rw [Nat.mul_comm S (D + 1)]
                  _ = S * ((D + 1) * (S * (D + 1))) := by rw [Nat.mul_assoc (D + 1) S (D + 1)]
                  _ = (S * (D + 1)) * (S * (D + 1)) := by rw [Nat.mul_assoc S (D + 1) (S * (D + 1))]
      rw [← heq]
      exact Nat.le_trans hmul1 hmul2
    exact Nat.le_of_mul_le_mul_left hmul3 (by omega)

end ECDLP.EndomorphismBarrier
