import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace FiberProfile

/-- Sum of products over all ways to choose the specified number of entries. -/
def weightedCount : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 0
  | m + 1, a :: R => weightedCount (m + 1) R + a * weightedCount m R
termination_by structural _ R => R

theorem weightedCount_zero (R : List ℕ) : weightedCount 0 R = 1 := by
  cases R <;> rfl

theorem weightedCount_nil_succ (m : ℕ) : weightedCount (m + 1) [] = 0 := rfl

theorem weightedCount_cons_succ (m a : ℕ) (R : List ℕ) :
    weightedCount (m + 1) (a :: R) = weightedCount (m + 1) R + a * weightedCount m R := rfl

theorem weightedCount_pos {R : List ℕ} (hR : ∀ a ∈ R, 0 < a) {m : ℕ}
    (hm : m ≤ R.length) : 0 < weightedCount m R := by
  induction R generalizing m with
  | nil =>
      have hzero : m = 0 := by simpa using hm
      subst m
      simp [weightedCount_zero]
  | cons a R ih =>
      cases m with
      | zero => simp [weightedCount_zero]
      | succ m =>
          have ha : 0 < a := hR a (by simp)
          have htail : ∀ b ∈ R, 0 < b := fun b hb => hR b (by simp [hb])
          have hm' : m ≤ R.length := by simpa using hm
          have hmul := Nat.mul_pos ha (ih htail hm')
          rw [weightedCount_cons_succ]
          omega

theorem weightedCount_two_head (m a b : ℕ) (R : List ℕ) :
    weightedCount (m + 2) (a :: b :: R) =
      weightedCount (m + 2) R + (a + b) * weightedCount (m + 1) R +
        a * b * weightedCount m R := by
  simp only [weightedCount_cons_succ]
  ring

theorem weightedCount_perm {R Q : List ℕ} (h : R.Perm Q) (m : ℕ) :
    weightedCount m R = weightedCount m Q := by
  induction h generalizing m with
  | nil => rfl
  | cons a h ih =>
      cases m with
      | zero => simp [weightedCount_zero]
      | succ m => simp only [weightedCount_cons_succ, ih]
  | swap a b R =>
      cases m with
      | zero => simp [weightedCount_zero]
      | succ m =>
          cases m with
          | zero =>
              simp only [weightedCount_cons_succ, weightedCount_zero, Nat.mul_one]
              omega
          | succ m =>
              rw [weightedCount_two_head, weightedCount_two_head]
              ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ m).trans (ih₂ m)

private theorem balance_product_lt {a b : ℕ} (hab : a + 2 ≤ b) :
    a * b < (a + 1) * (b - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 + k := ⟨b - (a + 2), by omega⟩
  have hsub : a + 2 + k - 1 = a + k + 1 := by omega
  rw [hsub]
  nlinarith

theorem balance_transfer_le {m a b : ℕ} {R : List ℕ} (hab : a + 2 ≤ b) :
    weightedCount m (a :: b :: R) ≤ weightedCount m ((a + 1) :: (b - 1) :: R) := by
  have hsum : a + 1 + (b - 1) = a + b := by omega
  cases m with
  | zero => simp [weightedCount_zero]
  | succ m =>
      cases m with
      | zero =>
          simp only [weightedCount_cons_succ, weightedCount_zero, Nat.mul_one]
          omega
      | succ m =>
          rw [weightedCount_two_head, weightedCount_two_head, hsum]
          exact Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (balance_product_lt hab).le) _

theorem balance_transfer {m a b : ℕ} {R : List ℕ} (hab : a + 2 ≤ b)
    (hm : m ≤ R.length) (hR : ∀ a ∈ R, 0 < a) :
    weightedCount (m + 2) (a :: b :: R) < weightedCount (m + 2) ((a + 1) :: (b - 1) :: R) := by
  have hsum : a + 1 + (b - 1) = a + b := by omega
  rw [weightedCount_two_head, weightedCount_two_head, hsum]
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_right (balance_product_lt hab) (weightedCount_pos hR hm)) _

theorem concentrate_transfer_le {m a b : ℕ} {R : List ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    weightedCount m ((a - 1) :: (b + 1) :: R) ≤ weightedCount m (a :: b :: R) := by
  have hgap : (a - 1) + 2 ≤ b + 1 := by omega
  have ha' : a - 1 + 1 = a := by omega
  simpa only [ha', Nat.add_sub_cancel] using balance_transfer_le (m := m) (R := R) hgap

theorem concentrate_transfer {m a b : ℕ} {R : List ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hm : m ≤ R.length) (hR : ∀ a ∈ R, 0 < a) :
    weightedCount (m + 2) ((a - 1) :: (b + 1) :: R) < weightedCount (m + 2) (a :: b :: R) := by
  have hgap : (a - 1) + 2 ≤ b + 1 := by omega
  have ha' : a - 1 + 1 = a := by omega
  simpa only [ha', Nat.add_sub_cancel] using balance_transfer hgap hm hR

end FiberProfile

namespace FiberProfile

private theorem balance_product_delta {a b : ℕ} (hab : a + 1 ≤ b) :
    (a + 1) * (b - 1) = a * b + (b - a - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
  have hleft : a + 1 + k - 1 = a + k := by omega
  have hright : a + 1 + k - a - 1 = k := by omega
  rw [hleft, hright]
  ring

/-- Increasing the smaller entry by one and decreasing the larger by one
changes the count by the product gain times the count from the remaining entries. -/
theorem weightedCount_balance_delta (m : ℕ) {a b : ℕ} (R : List ℕ) (hab : a + 1 ≤ b) :
    weightedCount (m + 2) ((a + 1) :: (b - 1) :: R) =
      weightedCount (m + 2) (a :: b :: R) + (b - a - 1) * weightedCount m R := by
  have hsum : a + 1 + (b - 1) = a + b := by omega
  rw [weightedCount_two_head, weightedCount_two_head, hsum, balance_product_delta hab]
  ring

/-- Reversing the balanced transfer gives the exact loss from concentrating. -/
theorem weightedCount_concentrate_delta (m : ℕ) {a b : ℕ} (R : List ℕ)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    weightedCount (m + 2) (a :: b :: R) =
      weightedCount (m + 2) ((a - 1) :: (b + 1) :: R) + (b - a + 1) * weightedCount m R := by
  have hgap : (a - 1) + 1 ≤ b + 1 := by omega
  have ha' : a - 1 + 1 = a := by omega
  have hd : b + 1 - (a - 1) - 1 = b - a + 1 := by omega
  simpa only [ha', Nat.add_sub_cancel, hd] using weightedCount_balance_delta m R hgap

end FiberProfile


namespace FiberProfile

/-- Choices of exactly `m` labeled elements, with at most one element from each fiber.
The next fiber is either skipped or contributes one element of `Fin s`. -/
inductive Selection : List ℕ → ℕ → Type where
  | empty : Selection [] 0
  | skip {s : ℕ} {sizes : List ℕ} {m : ℕ} : Selection sizes m → Selection (s :: sizes) m
  | take {s : ℕ} {sizes : List ℕ} {m : ℕ} :
      Fin s → Selection sizes m → Selection (s :: sizes) (m + 1)

private def emptyChoice : (sizes : List ℕ) → Selection sizes 0
  | [] => .empty
  | _ :: sizes => .skip (emptyChoice sizes)

private theorem eq_emptyChoice (sizes : List ℕ) (choice : Selection sizes 0) :
    choice = emptyChoice sizes := by
  induction sizes with
  | nil => cases choice; rfl
  | cons s sizes ih =>
      cases choice with
      | skip rest => exact congrArg Selection.skip (ih rest)

private def zeroEquiv (sizes : List ℕ) : Selection sizes 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => emptyChoice sizes
  left_inv := fun choice => (eq_emptyChoice sizes choice).symm
  right_inv := by intro x; cases x; rfl

private def nilSuccEquiv (m : ℕ) : Selection [] (m + 1) ≃ Empty where
  toFun := fun x => nomatch x
  invFun := fun x => nomatch x
  left_inv := fun x => nomatch x
  right_inv := fun x => nomatch x

/-- The first fiber is either skipped or contributes one of its `s` labels. -/
def selectionStepEquiv (s : ℕ) (sizes : List ℕ) (m : ℕ) :
    Selection (s :: sizes) (m + 1) ≃ Selection sizes (m + 1) ⊕ (Fin s × Selection sizes m) where
  toFun
    | .skip rest => .inl rest
    | .take j rest => .inr (j, rest)
  invFun
    | .inl rest => .skip rest
    | .inr (j, rest) => .take j rest
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (rest | ⟨j, rest⟩) <;> rfl

instance instFintypeSelection : (sizes : List ℕ) → (m : ℕ) → Fintype (Selection sizes m)
  | sizes, 0 => Fintype.ofEquiv Unit (zeroEquiv sizes).symm
  | [], m + 1 => Fintype.ofEquiv Empty (nilSuccEquiv m).symm
  | s :: sizes, m + 1 =>
      letI : Fintype (Selection sizes (m + 1)) := instFintypeSelection sizes (m + 1)
      letI : Fintype (Selection sizes m) := instFintypeSelection sizes m
      Fintype.ofEquiv _ (selectionStepEquiv s sizes m).symm

theorem selection_card_zero (sizes : List ℕ) : Fintype.card (Selection sizes 0) = 1 := by
  simpa using Fintype.card_congr (zeroEquiv sizes)

theorem selection_card_nil_succ (m : ℕ) : Fintype.card (Selection [] (m + 1)) = 0 := by
  simpa using Fintype.card_congr (nilSuccEquiv m)

theorem selection_card_cons_succ (m s : ℕ) (sizes : List ℕ) :
    Fintype.card (Selection (s :: sizes) (m + 1)) =
      Fintype.card (Selection sizes (m + 1)) + s * Fintype.card (Selection sizes m) := by
  calc
    _ = Fintype.card (Selection sizes (m + 1) ⊕ (Fin s × Selection sizes m)) :=
      Fintype.card_congr (selectionStepEquiv s sizes m)
    _ = _ := by simp

/-- The product with one factor `1 + sX` for each fiber of size `s`. -/
noncomputable def fiberPoly : List ℕ → Polynomial ℕ
  | [] => 1
  | s :: sizes => (1 + Polynomial.C s * Polynomial.X) * fiberPoly sizes

theorem fiberPoly_coeff_zero (sizes : List ℕ) : (fiberPoly sizes).coeff 0 = 1 := by
  induction sizes with
  | nil => simp [fiberPoly]
  | cons s sizes ih =>
      simp only [fiberPoly, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, add_zero, ih]

theorem fiberPoly_coeff_nil_succ (m : ℕ) : (fiberPoly []).coeff (m + 1) = 0 := by
  simp [fiberPoly, Polynomial.coeff_one]

theorem fiberPoly_coeff_cons_succ (m s : ℕ) (sizes : List ℕ) :
    (fiberPoly (s :: sizes)).coeff (m + 1) =
      (fiberPoly sizes).coeff (m + 1) + s * (fiberPoly sizes).coeff m := by
  simp only [fiberPoly, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

/-- The coefficient of `X^m` counts the labeled selections with no repeated fiber. -/
theorem card_selection_eq_coeff (m : ℕ) (sizes : List ℕ) :
    Fintype.card (Selection sizes m) = (fiberPoly sizes).coeff m := by
  induction sizes generalizing m with
  | nil =>
      cases m with
      | zero => rw [selection_card_zero, fiberPoly_coeff_zero]
      | succ m => rw [selection_card_nil_succ, fiberPoly_coeff_nil_succ]
  | cons s sizes ih =>
      cases m with
      | zero => rw [selection_card_zero, fiberPoly_coeff_zero]
      | succ m => rw [selection_card_cons_succ, fiberPoly_coeff_cons_succ, ih (m + 1), ih m]

end FiberProfile

namespace FiberProfile

/-- The recurrence for weighted counts is the coefficient recurrence of the product. -/
theorem weightedCount_eq_coeff (m : ℕ) (sizes : List ℕ) :
    weightedCount m sizes = (fiberPoly sizes).coeff m := by
  induction sizes generalizing m with
  | nil =>
      cases m with
      | zero => rw [weightedCount_zero, fiberPoly_coeff_zero]
      | succ m => rw [weightedCount_nil_succ, fiberPoly_coeff_nil_succ]
  | cons s sizes ih =>
      cases m with
      | zero => rw [weightedCount_zero, fiberPoly_coeff_zero]
      | succ m => rw [weightedCount_cons_succ, fiberPoly_coeff_cons_succ, ih (m + 1), ih m]

theorem card_selection_eq_weightedCount (m : ℕ) (sizes : List ℕ) :
    Fintype.card (Selection sizes m) = weightedCount m sizes :=
  (card_selection_eq_coeff m sizes).trans (weightedCount_eq_coeff m sizes).symm

end FiberProfile


namespace FiberProfile

def PositiveProfile (xs : List ℕ) : Prop := ∀ a ∈ xs, 0 < a

def BalancedProfile (xs : List ℕ) : Prop := ∀ a ∈ xs, ∀ b ∈ xs, b ≤ a + 1

def concentratedProfile (xs : List ℕ) : List ℕ :=
  (xs.sum - (xs.length - 1)) :: List.replicate (xs.length - 1) 1

def balancedCanonical (xs : List ℕ) : List ℕ :=
  List.replicate (xs.length - xs.sum % xs.length) (xs.sum / xs.length) ++
    List.replicate (xs.sum % xs.length) (xs.sum / xs.length + 1)

private def squareMass (xs : List ℕ) : ℕ := (xs.map (· ^ 2)).sum

private theorem squareMass_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    squareMass xs = squareMass ys := (h.map _).sum_nat

private theorem squareMass_le (xs : List ℕ) : squareMass xs ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => simp [squareMass]
  | cons a xs ih =>
    change a ^ 2 + squareMass xs ≤ (a + xs.sum) ^ 2
    nlinarith only [ih, Nat.zero_le (a * xs.sum)]

private theorem squareMass_balance {a b : ℕ} {R : List ℕ} (hab : a + 2 ≤ b) :
    squareMass ((a + 1) :: (b - 1) :: R) < squareMass (a :: b :: R) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  simp only [squareMass, List.map_cons, List.sum_cons, Nat.succ_sub_one]
  nlinarith only [hab]

private theorem squareMass_concentrate {a b : ℕ} {R : List ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    squareMass (a :: b :: R) < squareMass ((a - 1) :: (b + 1) :: R) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  simp only [squareMass, List.map_cons, List.sum_cons, Nat.succ_sub_one]
  nlinarith only [hab]

private theorem positive_pair {a b : ℕ} {R : List ℕ} (ha : 0 < a) (hb : 0 < b)
    (hR : PositiveProfile R) : PositiveProfile (a :: b :: R) := by
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · exact ha
  · exact hb
  · exact hR _ hz

/-- Repeated balancing gives a balanced profile with the original total and length
and no smaller score. The sum of squares is a strictly decreasing measure. -/
theorem exists_balanced_ge (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, a + 2 ≤ b → PositiveProfile (a :: b :: R) →
      score (a :: b :: R) ≤ score ((a + 1) :: (b - 1) :: R))
    (xs : List ℕ) (hpos : PositiveProfile xs) :
    ∃ ys : List ℕ, ys.length = xs.length ∧ ys.sum = xs.sum ∧ PositiveProfile ys ∧
      BalancedProfile ys ∧ score xs ≤ score ys := by
  suffices H : ∀ n : ℕ, ∀ xs : List ℕ, squareMass xs = n → PositiveProfile xs →
      ∃ ys : List ℕ, ys.length = xs.length ∧ ys.sum = xs.sum ∧ PositiveProfile ys ∧
        BalancedProfile ys ∧ score xs ≤ score ys from H _ _ rfl hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hn hp
    by_cases hbal : BalancedProfile xs
    · exact ⟨xs, rfl, rfl, hp, hbal, le_rfl⟩
    unfold BalancedProfile at hbal
    push Not at hbal
    obtain ⟨a, ha, b, hb, hab⟩ := hbal
    let tail := xs.erase a
    have hbt : b ∈ tail := (List.mem_erase_of_ne (show b ≠ a by omega)).mpr hb
    let R := tail.erase b
    have hP : xs.Perm (a :: b :: R) :=
      (List.perm_cons_erase ha).trans ((List.perm_cons_erase hbt).cons a)
    have hpos' : PositiveProfile (a :: b :: R) := fun z hz => hp z (hP.mem_iff.mpr hz)
    let zs := (a + 1) :: (b - 1) :: R
    have hzpos : PositiveProfile zs := positive_pair (by omega) (by omega)
      (fun z hz => hpos' z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    have hzn : squareMass zs < n :=
      (squareMass_balance (show a + 2 ≤ b by omega)).trans_eq ((squareMass_perm hP).symm.trans hn)
    obtain ⟨ys, hlen, hsum, hypos, hybal, hyscore⟩ := ih _ hzn zs rfl hzpos
    have hzlen : zs.length = xs.length := by simpa [zs] using hP.length_eq.symm
    have hzsum : zs.sum = xs.sum := by
      have h := hP.sum_nat
      simp only [zs, List.sum_cons] at h ⊢
      omega
    have hzscore : score xs ≤ score zs := by
      rw [hperm hP]
      exact hstep (by omega) hpos'
    exact ⟨ys, hlen.trans hzlen, hsum.trans hzsum, hypos, hybal, hzscore.trans hyscore⟩

/-- The profile with all but one fiber equal to one has no larger score than the
original nonempty positive profile. The deficit in the sum of squares decreases. -/
theorem concentrated_le (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, 2 ≤ a → a ≤ b → PositiveProfile (a :: b :: R) →
      score ((a - 1) :: (b + 1) :: R) ≤ score (a :: b :: R))
    (xs : List ℕ) (hne : xs ≠ []) (hpos : PositiveProfile xs) :
    score (concentratedProfile xs) ≤ score xs := by
  let cost := fun xs : List ℕ => xs.sum ^ 2 - squareMass xs
  suffices H : ∀ n : ℕ, ∀ xs : List ℕ, cost xs = n → xs ≠ [] → PositiveProfile xs →
      score (concentratedProfile xs) ≤ score xs from H _ _ rfl hne hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hn hne hp
    let b := xs.max hne
    have hbm : b ∈ xs := List.max_mem hne
    let tail := xs.erase b
    have hP : xs.Perm (b :: tail) := List.perm_cons_erase hbm
    have ht : ∀ a ∈ tail, a ∈ xs := fun a ha => hP.mem_iff.mpr (List.mem_cons_of_mem _ ha)
    by_cases hex : ∃ a ∈ tail, 2 ≤ a
    · obtain ⟨a, ha, ha2⟩ := hex
      have hab : a ≤ b := List.le_max_of_mem (ht a ha)
      let R := tail.erase a
      have hP' : xs.Perm (a :: b :: R) :=
        hP.trans (((List.perm_cons_erase ha).cons b).trans (List.Perm.swap a b R))
      have hp' : PositiveProfile (a :: b :: R) := fun z hz => hp z (hP'.mem_iff.mpr hz)
      let zs := (a - 1) :: (b + 1) :: R
      have hzlen : zs.length = xs.length := by simpa [zs] using hP'.length_eq.symm
      have hzsum : zs.sum = xs.sum := by
        have h := hP'.sum_nat
        simp only [zs, List.sum_cons] at h ⊢
        omega
      have hzpos : PositiveProfile zs := positive_pair (by omega) (by omega)
        (fun z hz => hp' z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      have hmass : squareMass xs < squareMass zs :=
        (squareMass_perm hP').trans_lt (squareMass_concentrate ha2 hab)
      have hcap : squareMass zs ≤ xs.sum ^ 2 := by rw [← hzsum]; exact squareMass_le zs
      have hzn : cost zs < n := by
        dsimp only [cost] at hn ⊢
        rw [hzsum]
        omega
      have hzscore : score zs ≤ score xs := by
        rw [hperm hP']
        exact hstep ha2 hab hp'
      have hrec := ih _ hzn zs rfl (by simp [zs]) hzpos
      rw [show concentratedProfile zs = concentratedProfile xs by
        simp only [concentratedProfile, hzlen, hzsum]] at hrec
      exact hrec.trans hzscore
    · have htail : tail = List.replicate tail.length 1 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun a ha => by
          have hlow := hp a (ht a ha)
          have hhigh : ¬ 2 ≤ a := fun h => hex ⟨a, ha, h⟩
          omega⟩
      have hlen : xs.length = tail.length + 1 := by simpa using hP.length_eq
      have hsum : xs.sum = b + tail.length := by
        have h := hP.sum_nat
        simp only [List.sum_cons] at h
        simpa [show tail.sum = tail.length by nth_rewrite 1 [htail]; simp] using h
      have hfinal : concentratedProfile xs = b :: tail := by
        rw [concentratedProfile, hlen, hsum]
        simp only [Nat.add_sub_cancel]
        rw [htail]
        simp
      rw [hfinal, ← hperm hP]

private theorem count_two_values {xs : List ℕ} {a : ℕ}
    (h : ∀ x ∈ xs, x = a ∨ x = a + 1) :
    xs.count a + xs.count (a + 1) = xs.length ∧
      xs.sum = xs.length * a + xs.count (a + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hcnt, hsum⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x (List.mem_cons_self ..) with hxa | hxa
    · subst x
      simp only [List.count_cons_self, List.count_cons_of_ne (show a ≠ a + 1 by omega),
        List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      constructor <;> omega
    · subst x
      simp only [List.count_cons_self, List.count_cons_of_ne (show a + 1 ≠ a by omega),
        List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      constructor <;> omega

/-- Every balanced nonempty profile has the quotient/remainder multiplicities. -/
theorem balanced_perm_canonical {xs : List ℕ} (hne : xs ≠ []) (hbal : BalancedProfile xs) :
    xs.Perm (balancedCanonical xs) := by
  let a := xs.min hne
  have ha : a ∈ xs := List.min_mem hne
  have htwo : ∀ x ∈ xs, x = a ∨ x = a + 1 := by
    intro x hx
    have hlow : a ≤ x := List.min_le_of_mem hx
    have hhigh := hbal a ha x hx
    omega
  obtain ⟨hcnt, hsum⟩ := count_two_values htwo
  have hcntlt : xs.count (a + 1) < xs.length := by
    have hle : xs.count (a + 1) ≤ xs.length := List.count_le_length
    by_contra hn
    have heq : xs.count (a + 1) = xs.length := by omega
    have hbad : a + 1 = a := List.count_eq_length.mp heq a ha
    omega
  have hlen : 0 < xs.length := List.length_pos_iff.mpr hne
  have hdiv : xs.sum / xs.length = a := by
    rw [hsum, Nat.mul_add_div hlen, Nat.div_eq_of_lt hcntlt, Nat.add_zero]
  have hmod : xs.sum % xs.length = xs.count (a + 1) := by
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hcntlt]
  rw [balancedCanonical, hdiv, hmod]
  apply (List.perm_replicate_append_replicate (show a ≠ a + 1 by omega)).mpr
  exact ⟨by omega, rfl, fun x hx => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using htwo x hx⟩

/-- Balancing maximizes the score at the canonical quotient/remainder profile. -/
theorem balanced_canonical_ge (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, a + 2 ≤ b → PositiveProfile (a :: b :: R) →
      score (a :: b :: R) ≤ score ((a + 1) :: (b - 1) :: R))
    (xs : List ℕ) (hne : xs ≠ []) (hpos : PositiveProfile xs) :
    score xs ≤ score (balancedCanonical xs) := by
  obtain ⟨ys, hlen, hsum, _, hybal, hscore⟩ := exists_balanced_ge score hperm hstep xs hpos
  have hyne : ys ≠ [] := List.length_pos_iff.mp (by rw [hlen]; exact List.length_pos_iff.mpr hne)
  rw [hperm (balanced_perm_canonical hyne hybal), show balancedCanonical ys = balancedCanonical xs by
    simp only [balancedCanonical, hlen, hsum]] at hscore
  exact hscore

end FiberProfile

namespace FiberProfile

private theorem balanced_canonical_valid {xs : List ℕ} (hne : xs ≠ []) (hp : PositiveProfile xs) :
    (balancedCanonical xs).length = xs.length ∧ (balancedCanonical xs).sum = xs.sum ∧
      PositiveProfile (balancedCanonical xs) := by
  obtain ⟨ys, hlen, hsum, hy, hb, _⟩ :=
    exists_balanced_ge (fun _ => 0) (fun _ => rfl) (fun _ _ => le_rfl) xs hp
  have hyne : ys ≠ [] := List.length_pos_iff.mp (by rw [hlen]; exact List.length_pos_iff.mpr hne)
  have hPerm := balanced_perm_canonical hyne hb
  have hEq : balancedCanonical ys = balancedCanonical xs := by
    simp only [balancedCanonical, hlen, hsum]
  rw [← hEq]
  exact ⟨hPerm.length_eq.symm.trans hlen, hPerm.sum_nat.symm.trans hsum,
    fun a ha => hy a (hPerm.mem_iff.mpr ha)⟩

private theorem concentrated_profile_valid {xs : List ℕ} (hne : xs ≠ []) (hp : PositiveProfile xs) :
    (concentratedProfile xs).length = xs.length ∧ (concentratedProfile xs).sum = xs.sum ∧
      PositiveProfile (concentratedProfile xs) := by
  have hlen : 0 < xs.length := List.length_pos_iff.mpr hne
  have hsize : xs.length ≤ xs.sum := calc
    _ = 1 * xs.length := (Nat.one_mul _).symm
    _ ≤ xs.min hne * xs.length := Nat.mul_le_mul_right _ (hp _ (List.min_mem hne))
    _ ≤ xs.sum := List.min_mul_length_le_sum_nat hne
  refine ⟨?_, ?_, ?_⟩
  · simp only [concentratedProfile, List.length_cons, List.length_replicate]
    omega
  · simp only [concentratedProfile, List.sum_cons, List.sum_replicate_nat, Nat.mul_one]
    omega
  · intro a ha
    simp only [concentratedProfile, List.mem_cons] at ha
    rcases ha with rfl | ha
    · omega
    · rw [List.eq_of_mem_replicate ha]
      decide

end FiberProfile

namespace FiberProfile

private theorem balanced_of_global_maximum (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, a + 2 ≤ b → PositiveProfile (a :: b :: R) →
      (a :: b :: R).length = xs.length →
      score (a :: b :: R) < score ((a + 1) :: (b - 1) :: R))
    (hp : PositiveProfile xs)
    (hmax : ∀ ys, ys.length = xs.length → ys.sum = xs.sum → PositiveProfile ys → score ys ≤ score xs) :
    BalancedProfile xs := by
  by_contra hbal
  unfold BalancedProfile at hbal
  push Not at hbal
  obtain ⟨a, ha, b, hb, hab⟩ := hbal
  let tail := xs.erase a
  have hbt : b ∈ tail := (List.mem_erase_of_ne (show b ≠ a by omega)).mpr hb
  let R := tail.erase b
  have hP : xs.Perm (a :: b :: R) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hbt).cons a)
  have hp' : PositiveProfile (a :: b :: R) := fun z hz => hp z (hP.mem_iff.mpr hz)
  let ys := (a + 1) :: (b - 1) :: R
  have hylen : ys.length = xs.length := by simpa [ys] using hP.length_eq.symm
  have hysum : ys.sum = xs.sum := by
    have h := hP.sum_nat
    simp only [ys, List.sum_cons] at h ⊢
    omega
  have hypos : PositiveProfile ys := positive_pair (by omega) (by omega)
    (fun z hz => hp' z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  have himprove := (hperm hP).trans_lt (hstep (by omega) hp' hP.length_eq.symm)
  exact (not_lt_of_ge (hmax ys hylen hysum hypos)) himprove

private theorem concentrated_of_global_minimum (score : List ℕ → ℕ)
    (hperm : ∀ {xs ys}, xs.Perm ys → score xs = score ys)
    (hstep : ∀ {a b : ℕ} {R : List ℕ}, 2 ≤ a → a ≤ b → PositiveProfile (a :: b :: R) →
      (a :: b :: R).length = xs.length →
      score ((a - 1) :: (b + 1) :: R) < score (a :: b :: R))
    (hne : xs ≠ []) (hp : PositiveProfile xs)
    (hmin : ∀ ys, ys.length = xs.length → ys.sum = xs.sum → PositiveProfile ys → score xs ≤ score ys) :
    xs.Perm (concentratedProfile xs) := by
  let b := xs.max hne
  have hbm : b ∈ xs := List.max_mem hne
  let tail := xs.erase b
  have hP : xs.Perm (b :: tail) := List.perm_cons_erase hbm
  have ht : ∀ a ∈ tail, a ∈ xs := fun a ha => hP.mem_iff.mpr (List.mem_cons_of_mem _ ha)
  by_cases hex : ∃ a ∈ tail, 2 ≤ a
  · obtain ⟨a, ha, ha2⟩ := hex
    have hab : a ≤ b := List.le_max_of_mem (ht a ha)
    let R := tail.erase a
    have hP' : xs.Perm (a :: b :: R) :=
      hP.trans (((List.perm_cons_erase ha).cons b).trans (List.Perm.swap a b R))
    have hp' : PositiveProfile (a :: b :: R) := fun z hz => hp z (hP'.mem_iff.mpr hz)
    let ys := (a - 1) :: (b + 1) :: R
    have hylen : ys.length = xs.length := by simpa [ys] using hP'.length_eq.symm
    have hysum : ys.sum = xs.sum := by
      have h := hP'.sum_nat
      simp only [ys, List.sum_cons] at h ⊢
      omega
    have hypos : PositiveProfile ys := positive_pair (by omega) (by omega)
      (fun z hz => hp' z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    have himprove := (hstep ha2 hab hp' hP'.length_eq.symm).trans_eq (hperm hP').symm
    exact ((not_lt_of_ge (hmin ys hylen hysum hypos)) himprove).elim
  · have htail : tail = List.replicate tail.length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun a ha => by
        have hlow := hp a (ht a ha)
        have hhigh : ¬ 2 ≤ a := fun h => hex ⟨a, ha, h⟩
        omega⟩
    have hlen : xs.length = tail.length + 1 := by simpa using hP.length_eq
    have hsum : xs.sum = b + tail.length := by
      have h := hP.sum_nat
      simp only [List.sum_cons] at h
      simpa [show tail.sum = tail.length by nth_rewrite 1 [htail]; simp] using h
    have hfinal : concentratedProfile xs = b :: tail := by
      rw [concentratedProfile, hlen, hsum]
      simp only [Nat.add_sub_cancel]
      rw [htail]
      simp
    rw [hfinal]
    exact hP

end FiberProfile

namespace FiberProfile

theorem weightedCount_one (xs : List ℕ) : weightedCount 1 xs = xs.sum := by
  induction xs with
  | nil => exact weightedCount_nil_succ 0
  | cons a xs ih =>
      simp only [weightedCount_cons_succ, weightedCount_zero, Nat.mul_one, ih, List.sum_cons]
      exact Nat.add_comm _ _

theorem weightedCount_of_length_lt {m : ℕ} {xs : List ℕ} (hm : xs.length < m) :
    weightedCount m xs = 0 := by
  induction xs generalizing m with
  | nil =>
      cases m with
      | zero => simp at hm
      | succ m => exact weightedCount_nil_succ m
  | cons a xs ih =>
      cases m with
      | zero => simp at hm
      | succ m =>
          simp only [List.length_cons] at hm
          simp [weightedCount_cons_succ, ih (show xs.length < m + 1 by omega),
            ih (show xs.length < m by omega)]

theorem weightedCount_ones (m n : ℕ) : weightedCount m (List.replicate n 1) = n.choose m := by
  induction n generalizing m with
  | zero => cases m <;> simp [weightedCount_zero, weightedCount_nil_succ]
  | succ n ih =>
      cases m with
      | zero => simp [weightedCount_zero]
      | succ m =>
          rw [List.replicate_succ, weightedCount_cons_succ, Nat.one_mul, ih, ih, Nat.choose_succ_succ]
          exact Nat.add_comm _ _

theorem concentrated_count (xs : List ℕ) (m : ℕ) :
    weightedCount (m + 1) (concentratedProfile xs) =
      (xs.length - 1).choose (m + 1) + (xs.sum - (xs.length - 1)) * (xs.length - 1).choose m := by
  rw [concentratedProfile, weightedCount_cons_succ, weightedCount_ones, weightedCount_ones]

theorem fiberPoly_append (xs ys : List ℕ) : fiberPoly (xs ++ ys) = fiberPoly xs * fiberPoly ys := by
  induction xs with
  | nil => simp [fiberPoly]
  | cons a xs ih => simp [fiberPoly, ih, mul_assoc]

theorem fiberPoly_replicate (n a : ℕ) :
    fiberPoly (List.replicate n a) = (1 + Polynomial.C a * Polynomial.X) ^ n := by
  induction n with
  | zero => simp [fiberPoly]
  | succ n ih => rw [List.replicate_succ, fiberPoly, ih, pow_succ']

theorem balanced_polynomial (xs : List ℕ) :
    fiberPoly (balancedCanonical xs) =
      (1 + Polynomial.C (xs.sum / xs.length) * Polynomial.X) ^ (xs.length - xs.sum % xs.length) *
      (1 + Polynomial.C (xs.sum / xs.length + 1) * Polynomial.X) ^ (xs.sum % xs.length) := by
  rw [balancedCanonical, fiberPoly_append, fiberPoly_replicate, fiberPoly_replicate]

theorem sample_denominator_pos (xs : List ℕ) (m : ℕ) (hm : m ≤ xs.sum) :
    0 < xs.sum.choose m := Nat.choose_pos hm

theorem extrema_valid {xs : List ℕ} (hne : xs ≠ []) (hp : PositiveProfile xs) :
    ((balancedCanonical xs).length = xs.length ∧ (balancedCanonical xs).sum = xs.sum ∧
      PositiveProfile (balancedCanonical xs)) ∧
    ((concentratedProfile xs).length = xs.length ∧ (concentratedProfile xs).sum = xs.sum ∧
      PositiveProfile (concentratedProfile xs)) :=
  ⟨balanced_canonical_valid hne hp, concentrated_profile_valid hne hp⟩

theorem weightedCount_bounds (m : ℕ) {xs : List ℕ} (hne : xs ≠ []) (hp : PositiveProfile xs) :
    weightedCount m (concentratedProfile xs) ≤ weightedCount m xs ∧
      weightedCount m xs ≤ weightedCount m (balancedCanonical xs) := by
  exact ⟨concentrated_le (weightedCount m) (fun h => weightedCount_perm h m)
    (fun ha hab _ => concentrate_transfer_le ha hab) xs hne hp,
    balanced_canonical_ge (weightedCount m) (fun h => weightedCount_perm h m)
      (fun hab _ => balance_transfer_le hab) xs hne hp⟩

theorem repeat_free_extrema (m : ℕ) {xs : List ℕ} (hne : xs ≠ []) (hp : PositiveProfile xs) :
    Fintype.card (Selection (concentratedProfile xs) m) ≤ Fintype.card (Selection xs m) ∧
    Fintype.card (Selection xs m) ≤ Fintype.card (Selection (balancedCanonical xs) m) := by
  simpa only [card_selection_eq_weightedCount] using weightedCount_bounds m hne hp

theorem weightedCount_max_eq_iff (m : ℕ) {xs : List ℕ} (hne : xs ≠ [])
    (hp : PositiveProfile xs) (hm : m + 2 ≤ xs.length) :
    weightedCount (m + 2) xs = weightedCount (m + 2) (balancedCanonical xs) ↔
      xs.Perm (balancedCanonical xs) := by
  constructor
  · intro heq
    apply balanced_perm_canonical hne
    apply balanced_of_global_maximum (weightedCount (m + 2)) (fun h => weightedCount_perm h _)
    · intro a b R hab hpos hlen
      exact balance_transfer hab (by simp only [List.length_cons] at hlen; omega)
        (fun z hz => hpos z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    · exact hp
    · intro ys hylen hysum hypos
      have hyne : ys ≠ [] := List.length_pos_iff.mp (by rw [hylen]; exact List.length_pos_iff.mpr hne)
      have hycanonical : balancedCanonical ys = balancedCanonical xs := by
        simp only [balancedCanonical, hylen, hysum]
      rw [heq, ← hycanonical]
      exact (weightedCount_bounds _ hyne hypos).2
  · intro h
    exact weightedCount_perm h _

theorem weightedCount_min_eq_iff (m : ℕ) {xs : List ℕ} (hne : xs ≠ [])
    (hp : PositiveProfile xs) (hm : m + 2 ≤ xs.length) :
    weightedCount (m + 2) xs = weightedCount (m + 2) (concentratedProfile xs) ↔
      xs.Perm (concentratedProfile xs) := by
  constructor
  · intro heq
    apply concentrated_of_global_minimum (weightedCount (m + 2)) (fun h => weightedCount_perm h _)
    · intro a b R ha hab hpos hlen
      exact concentrate_transfer ha hab (by simp only [List.length_cons] at hlen; omega)
        (fun z hz => hpos z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    · exact hne
    · exact hp
    · intro ys hylen hysum hypos
      have hyne : ys ≠ [] := List.length_pos_iff.mp (by rw [hylen]; exact List.length_pos_iff.mpr hne)
      have hycanonical : concentratedProfile ys = concentratedProfile xs := by
        simp only [concentratedProfile, hylen, hysum]
      rw [heq, ← hycanonical]
      exact (weightedCount_bounds _ hyne hypos).1
  · intro h
    exact weightedCount_perm h _

end FiberProfile

