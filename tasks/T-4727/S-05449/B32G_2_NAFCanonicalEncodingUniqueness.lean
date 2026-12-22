import Mathlib.Tactic.Ring

namespace B32G_2

def evalNAF : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * evalNAF ds

def isNAFDigit (d : ℤ) : Prop := d = -1 ∨ d = 0 ∨ d = 1

def isNAF : List ℤ → Prop
  | [] => True
  | [d] => isNAFDigit d
  | d1 :: d2 :: ds => isNAFDigit d1 ∧ (d1 = 0 ∨ d2 = 0) ∧ isNAF (d2 :: ds)

def noTrailingZero : List ℤ → Prop
  | [] => True
  | [d] => d ≠ 0
  | _ :: d2 :: ds => noTrailingZero (d2 :: ds)

def isCanonicalNAF (l : List ℤ) : Prop := isNAF l ∧ noTrailingZero l

def toNAF : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    let m := n + 1
    if m % 2 = 0 then
      0 :: toNAF (m / 2)
    else if m % 4 = 1 then
      1 :: toNAF (m / 2)
    else
      (-1) :: toNAF (m / 2 + 1)
termination_by n => n
decreasing_by
  · omega
  · omega
  · omega

private lemma toNAF_zero : toNAF 0 = [] := by simp [toNAF]

private lemma toNAF_succ (k : ℕ) :
    toNAF (k + 1) =
      if (k + 1) % 2 = 0 then 0 :: toNAF ((k + 1) / 2)
      else if (k + 1) % 4 = 1 then 1 :: toNAF ((k + 1) / 2)
      else (-1) :: toNAF ((k + 1) / 2 + 1) := by
  rw [toNAF]

private lemma toNAF_eval : ∀ n : ℕ, evalNAF (toNAF n) = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [toNAF_zero, evalNAF]
    | succ k =>
      rw [toNAF_succ]
      split_ifs with h2 h4
      · simp only [evalNAF, ih ((k + 1) / 2) (by omega)]; omega
      · simp only [evalNAF, ih ((k + 1) / 2) (by omega)]; omega
      · simp only [evalNAF, ih ((k + 1) / 2 + 1) (by omega)]; omega

private lemma toNAF_head_zero_of_even : ∀ n : ℕ, n > 0 → n % 2 = 0 →
    ∃ t, toNAF n = 0 :: t := by
  intro n hpos hev
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨toNAF ((k + 1) / 2), ?_⟩
    rw [toNAF_succ]; simp [hev]

private lemma toNAF_canonical : ∀ n : ℕ, isCanonicalNAF (toNAF n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [toNAF_zero]; exact ⟨trivial, trivial⟩
    | succ k =>
      rw [toNAF_succ]
      split_ifs with h2 h4
      · have hsub := ih ((k + 1) / 2) (by omega)
        have hne : toNAF ((k + 1) / 2) ≠ [] := by
          intro hnil
          have hev := toNAF_eval ((k + 1) / 2)
          rw [hnil] at hev; simp [evalNAF] at hev; omega
        cases hlist : toNAF ((k + 1) / 2) with
        | nil => exact absurd hlist hne
        | cons d2 ds =>
          rw [hlist] at hsub
          exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl, hsub.1⟩, hsub.2⟩
      · have hsub := ih ((k + 1) / 2) (by omega)
        by_cases h0 : (k + 1) / 2 = 0
        · rw [h0, toNAF_zero]; exact ⟨Or.inr (Or.inr rfl), by unfold noTrailingZero; omega⟩
        · have heven : ((k + 1) / 2) % 2 = 0 := by omega
          rcases toNAF_head_zero_of_even ((k + 1) / 2) (by omega) heven with ⟨ds, hds⟩
          rw [hds] at hsub ⊢
          exact ⟨⟨Or.inr (Or.inr rfl), Or.inr rfl, hsub.1⟩, hsub.2⟩
      · have hsub := ih ((k + 1) / 2 + 1) (by omega)
        have heven : ((k + 1) / 2 + 1) % 2 = 0 := by omega
        rcases toNAF_head_zero_of_even ((k + 1) / 2 + 1) (by omega) heven with ⟨ds, hds⟩
        rw [hds] at hsub ⊢
        exact ⟨⟨Or.inl rfl, Or.inr rfl, hsub.1⟩, hsub.2⟩

private lemma evalNAF_zero_iff : ∀ l : List ℤ, isCanonicalNAF l → evalNAF l = 0 → l = [] := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons d ds ih =>
    cases ds with
    | nil =>
      intro hc hev
      simp only [evalNAF, mul_zero, add_zero] at hev
      exact absurd hev hc.2
    | cons d2 rest =>
      intro hc hev
      rcases hc with ⟨⟨hd, hadj, htail⟩, hntz⟩
      rw [show evalNAF (d :: d2 :: rest) = d + 2 * evalNAF (d2 :: rest) from rfl] at hev
      have hd0 : d = 0 := by
        rcases hd with rfl | rfl | rfl <;> omega
      subst hd0
      have hev2 : evalNAF (d2 :: rest) = 0 := by omega
      have hnil := ih ⟨htail, hntz⟩ hev2
      simp at hnil

private lemma naf_unique : ∀ l1 l2 : List ℤ,
    isCanonicalNAF l1 → isCanonicalNAF l2 → evalNAF l1 = evalNAF l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ hc2 hev
    exact (evalNAF_zero_iff l2 hc2 hev.symm).symm
  | cons d1 t1 ih =>
    intro l2 hc1 hc2 hev
    cases l2 with
    | nil =>
      exact evalNAF_zero_iff (d1 :: t1) hc1 hev
    | cons d2 t2 =>
      have hd1 : isNAFDigit d1 := by cases t1 <;> [exact hc1.1; exact hc1.1.1]
      have hd2 : isNAFDigit d2 := by cases t2 <;> [exact hc2.1; exact hc2.1.1]
      have htail1 : isCanonicalNAF t1 := by
        cases t1 with
        | nil => exact ⟨trivial, trivial⟩
        | cons _ _ => exact ⟨hc1.1.2.2, hc1.2⟩
      have htail2 : isCanonicalNAF t2 := by
        cases t2 with
        | nil => exact ⟨trivial, trivial⟩
        | cons _ _ => exact ⟨hc2.1.2.2, hc2.2⟩
      simp only [evalNAF] at hev
      by_cases h1z : d1 = 0
      · subst h1z
        have h2z : d2 = 0 := by rcases hd2 with rfl | rfl | rfl <;> omega
        subst h2z
        congr 1
        exact ih t2 htail1 htail2 (by omega)
      · have h2nz : d2 ≠ 0 := by
          intro h2z; subst h2z; rcases hd1 with rfl | rfl | rfl <;> omega
        have hev1_even : evalNAF t1 % 2 = 0 := by
          cases t1 with
          | nil => simp [evalNAF]
          | cons a1 r1 =>
            have ha1 : a1 = 0 := hc1.1.2.1.resolve_left h1z
            subst ha1; simp [evalNAF]
        have hev2_even : evalNAF t2 % 2 = 0 := by
          cases t2 with
          | nil => simp [evalNAF]
          | cons a2 r2 =>
            have ha2 : a2 = 0 := hc2.1.2.1.resolve_left h2nz
            subst ha2; simp [evalNAF]
        have hdeq : d1 = d2 := by
          rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl <;> omega
        subst hdeq
        congr 1
        exact ih t2 htail1 htail2 (by omega)

/-- Non-Adjacent Form (`NAF`) Computable Existence, Evaluation Correctness & Canonical Uniqueness
    Theorem (Reitwiesner 1960 / Morain-Olivos 1990). -/
theorem naf_existence_and_canonical_uniqueness :
    (∀ n : ℕ, evalNAF (toNAF n) = (n : ℤ) ∧ isCanonicalNAF (toNAF n)) ∧
    (∀ l1 l2 : List ℤ, isCanonicalNAF l1 → isCanonicalNAF l2 → evalNAF l1 = evalNAF l2 → l1 = l2) :=
  ⟨fun n => ⟨toNAF_eval n, toNAF_canonical n⟩, naf_unique⟩

end B32G_2
