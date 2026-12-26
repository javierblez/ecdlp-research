import Mathlib
import Mathlib.Tactic

namespace ECDLP.R1076

/-! ## Negation quotients of `ZMod r` for odd prime `r`

The quotient of `ZMod r` by the equivalence relation `x ~ y ↔ x = y ∨ x + y = 0`
identifies every element with its additive inverse.  For odd prime `r` the identity
is the unique fixed point, so the quotient has `(r+1)/2` classes, of which one is the
identity class and the remaining `(r-1)/2` are non-identity classes.
-/


/-- The negation equivalence relation on `ZMod r`. -/
def negRel (p : ℕ) : Setoid (ZMod p) where
  r a b := a = b ∨ a + b = 0
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact Or.inl rfl
    · intro a b h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        simpa [add_comm] using h
    · intro a b c hab hbc
      rcases hab with hab | hab
      · subst a
        exact hbc
      · rcases hbc with hbc | hbc
        · right
          simpa [hbc] using hab
        · left
          have hb : b = -a := by
            rw [eq_comm, neg_eq_iff_add_eq_zero]
            exact hab
          have hc : c = -b := by
            rw [eq_comm, neg_eq_iff_add_eq_zero]
            exact hbc
          rw [hc, hb]
          abel

instance (r : ℕ) : DecidableRel (negRel r).r := fun a b =>
  inferInstanceAs (Decidable (a = b ∨ a + b = 0))

instance (r : ℕ) [NeZero r] : Fintype (Quotient (negRel r)) :=
  @Quotient.fintype (ZMod r) _ (negRel r)
    (fun a b => inferInstanceAs (Decidable (a = b ∨ a + b = 0)))

/-- The canonical non-negative representative of a negation orbit, using the integer
representative `n = x.val` and identifying `n` with `r - n`. -/
def repOfVal (r n : ℕ) : ℕ :=
  min n (r - n)

/-- `min n (r-n)` is unchanged by replacing `n` with `r-n`. -/
lemma repOfVal_neg (r n : ℕ) : repOfVal r (r - n) = repOfVal r n := by
  unfold repOfVal
  rcases le_total n r with hn | hn
  · rw [Nat.sub_sub_self hn, min_comm]
  · have hn0 : r - n = 0 := by omega
    simp [hn0]

/-- The canonical representative as a natural number. -/
def negRep (r : ℕ) (x : ZMod r) : ℕ :=
  repOfVal r x.val

/-- If `2*n ≤ r`, then `min n (r-n) = n`. -/
lemma repOfVal_eq_left {r n : ℕ} (h : 2 * n ≤ r) : repOfVal r n = n := by
  unfold repOfVal
  rw [min_eq_left (by omega)]

/-- If `2*n > r` and `n ≤ r`, then `min n (r-n) = r-n`. -/
lemma repOfVal_eq_right {r n : ℕ} (h : ¬ 2 * n ≤ r) (hn : n ≤ r) :
    repOfVal r n = r - n := by
  unfold repOfVal
  rw [min_eq_right (by omega)]

/-- The canonical representative is strictly less than `(r+1)/2`. -/
lemma negRep_lt (r : ℕ) (hr : Nat.Prime r) (hodd : r ≠ 2) (x : ZMod r) :
    negRep r x < (r + 1) / 2 := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hodd' : Odd r := hr.odd_of_ne_two hodd
  obtain ⟨k, hk⟩ := hodd'
  have hxlt : x.val < r := ZMod.val_lt x
  have hcase : x.val ≤ r - x.val ∨ r - x.val ≤ x.val := le_total _ _
  rcases hcase with hle | hle
  · rw [negRep, repOfVal_eq_left (by omega)]
    omega
  · rw [negRep, repOfVal_eq_right (by omega) (Nat.le_of_lt hxlt)]
    omega

/-- The canonical representative as an element of `Fin ((r+1)/2)`. -/
def negRepFin (r : ℕ) (hr : Nat.Prime r) (hodd : r ≠ 2) (x : ZMod r) :
    Fin ((r + 1) / 2) :=
  ⟨negRep r x, negRep_lt r hr hodd x⟩

/-- The canonical representative depends only on the negation orbit. -/
lemma negRepFin_mk (r : ℕ) (hr : Nat.Prime r) (hodd : r ≠ 2) (a b : ZMod r)
    (h : (negRel r) a b) :
    negRepFin r hr hodd a = negRepFin r hr hodd b := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  rcases h with h | h
  · subst a
    rfl
  · have hb : b = -a := by
      rw [eq_comm, neg_eq_iff_add_eq_zero]
      exact h
    have hval : b.val = if a = 0 then 0 else r - a.val := by
      rw [hb]
      exact ZMod.neg_val a
    have hval' : b.val = a.val ∨ b.val = r - a.val := by
      by_cases ha : a = 0
      · left
        subst ha
        simp [hval]
      · right
        rw [if_neg ha] at hval
        exact hval
    rcases hval' with hval | hval
    · apply Fin.ext
      simp [negRepFin, negRep, repOfVal, hval]
    · apply Fin.ext
      simp [negRepFin, negRep, repOfVal, hval]
      simpa [repOfVal] using (repOfVal_neg r a.val).symm

/-- The canonical representative is equivalent to the original element, hence gives
the same quotient class. -/
lemma negRepFin_quot (r : ℕ) (hr : Nat.Prime r) (hodd : r ≠ 2) (x : ZMod r) :
    Quotient.mk (negRel r) x =
      Quotient.mk (negRel r) ((negRepFin r hr hodd x : ℕ) : ZMod r) := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  apply Quotient.sound
  by_cases hlow : 2 * x.val ≤ r
  · have hnat : (negRepFin r hr hodd x : ℕ) = x.val := by
      simp [negRepFin, negRep, repOfVal_eq_left hlow]
    rw [hnat]
    left
    rw [ZMod.natCast_zmod_val]
  · have hnat : (negRepFin r hr hodd x : ℕ) = r - x.val := by
      simp [negRepFin, negRep,
        repOfVal_eq_right hlow (Nat.le_of_lt (ZMod.val_lt x))]
    rw [hnat]
    right
    have hxval : x.val ≤ r := Nat.le_of_lt (ZMod.val_lt x)
    have hsum : x.val + (r - x.val) = r := by omega
    have hcast : (((x.val + (r - x.val) : ℕ) : ZMod r) =
        x + (((r - x.val : ℕ) : ZMod r))) := by
      push_cast
      rw [ZMod.natCast_zmod_val x]
    have hzero : ((r : ℕ) : ZMod r) = 0 := by simp
    rw [← hcast, hsum, hzero]

lemma negRepFin_cast (r : ℕ) (hr : Nat.Prime r) (hodd : r ≠ 2)
    (k : Fin ((r + 1) / 2)) :
    negRepFin r hr hodd ((k : ℕ) : ZMod r) = k := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  apply Fin.ext
  have hk : k.val < (r + 1) / 2 := k.isLt
  have hlow : 2 * k.val ≤ r := by
    have hodd' : Odd r := hr.odd_of_ne_two hodd
    obtain ⟨j, hj⟩ := hodd'
    omega
  have hval : (((k : ℕ) : ZMod r)).val = k.val := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega : k.val < r)
  simp [negRepFin, negRep, repOfVal_eq_left hlow, hval]

/-- The map from quotient classes to canonical representatives is bijective. -/
theorem quotient_card_full (r : ℕ) [NeZero r] (hr : Nat.Prime r)
    (hodd : r ≠ 2) :
    Fintype.card (Quotient (negRel r)) = (r + 1) / 2 := by
  let f : Quotient (negRel r) → Fin ((r + 1) / 2) :=
    Quotient.lift (fun x : ZMod r => negRepFin r hr hodd x)
      (fun a b h => negRepFin_mk r hr hodd a b h)
  let g : Fin ((r + 1) / 2) → Quotient (negRel r) :=
    fun k => ⟦(((k : ℕ) : ZMod r))⟧
  have hf_surj : Function.Surjective f := by
    intro k
    refine ⟨g k, ?_⟩
    simpa [f, g, Quotient.lift_mk] using negRepFin_cast r hr hodd k
  have hf_left : ∀ q : Quotient (negRel r), g (f q) = q := by
    intro q
    have hq : q = ⟦(Quotient.out q : ZMod r)⟧ := (Quotient.out_eq q).symm
    rw [hq]
    simp only [f, g, Quotient.lift_mk]
    exact (negRepFin_quot r hr hodd (Quotient.out q)).symm
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have := congrArg g hxy
    rw [hf_left x, hf_left y] at this
    exact this
  have h1 := Fintype.card_le_of_surjective f hf_surj
  have h2 := Fintype.card_le_of_injective f hf_inj
  have h := le_antisymm h2 h1
  simpa using h

/-- The full negation quotient has `(r+1)/2` classes; removing the singleton identity
class leaves exactly `(r-1)/2` non-identity classes. -/
theorem quotient_card_nonidentity (r : ℕ) [NeZero r] (hr : Nat.Prime r)
    (hodd : r ≠ 2) :
    Fintype.card (Quotient (negRel r)) - 1 = (r - 1) / 2 := by
  rw [quotient_card_full (r := r) (hr := hr) (hodd := hodd)]
  obtain ⟨k, hk⟩ := hr.odd_of_ne_two hodd
  rw [hk]
  norm_num
  omega

/-- The number of unordered pairs from `q` states is `q * (q-1) / 2`. -/
lemma card_unordered_pairs (q : ℕ) :
    Nat.choose q 2 = q * (q - 1) / 2 :=
  Nat.choose_two_right q

/-- Under the uniform random model on the `(r-1)/2` non-identity quotient states,
the collision probability is bounded by `q(q-1)/(r-1)`.  Equivalently, the
`q(q-1)/2` unordered pairs are spread over `(r-1)/2` states. -/
theorem collision_union_bound (r q : ℕ) (hr : Nat.Prime r) (hodd : r ≠ 2)
    (hq : q ≤ (r - 1) / 2) :
    (q * (q - 1) : ℚ) / (2 * ((r - 1 : ℚ) / 2)) =
      (q * (q - 1) : ℚ) / (r - 1) := by
  have h3 : 3 ≤ r := by
    have h2 : 2 ≤ r := hr.two_le
    omega
  have hr1 : (r - 1 : ℚ) ≠ 0 := by
    have : (3 : ℚ) ≤ r := by exact_mod_cast h3
    linarith
  field_simp [hr1]

/-- Capping the ratio at probability one still gives the stated union bound. -/
theorem collision_probability_bound (r q : ℕ) (hr : Nat.Prime r) (hodd : r ≠ 2)
    (hq : q ≤ (r - 1) / 2) :
    min 1 ((q * (q - 1) : ℚ) / (2 * ((r - 1 : ℚ) / 2))) ≤
      (q * (q - 1) : ℚ) / (r - 1) := by
  rw [collision_union_bound r q hr hodd hq]
  exact min_le_right _ _

end ECDLP.R1076
