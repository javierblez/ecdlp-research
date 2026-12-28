import Mathlib

/-!
# T-9987: blinding bijection and zero-slack worst-case/average-case theorem

Formalization in `ECDLP.R1091.Blinding` of the random-self-reducibility core for
prime-order ECDLP:

1. translation `s ↦ n + s` on `ZMod r` is bijective;
2. for a fixed `n` and a solvable set `S`, exactly `|S|` blinding values `s`
   satisfy `n + s ∈ S` (zero slack), so the worst-case success fraction equals
   the average-case fraction `|S|/r`;
3. the first `r` multiples of a point `P` of exact order `r` are pairwise
   distinct, so `k ↦ [k]P` injects `Z/rZ` into `<P>`.

No `sorry`; only standard Mathlib axioms are used.
-/

namespace ECDLP.R1091.Blinding

section ZMod

variable {r : ℕ} [NeZero r]

/-- Translation by a fixed element is a bijection on `ZMod r`. -/
theorem add_bijective (n : ZMod r) : Function.Bijective (fun s : ZMod r => n + s) := by
  refine ⟨fun a b h => ?_, fun y => ⟨y - n, ?_⟩⟩
  · exact add_left_cancel (a := n) (b := a) (c := b) h
  · show n + (y - n) = y
    abel

/-- The cardinality of `ZMod r` is `r`. -/
theorem card_zmod : Fintype.card (ZMod r) = r := ZMod.card r

/-- Zero-slack blinding: exactly the elements of `S` are hit, with no slack. -/
theorem zero_slack_card (n : ZMod r) (S : Set (ZMod r)) :
    Nat.card {s : ZMod r | n + s ∈ S} = Nat.card S := by
  let f : {s : ZMod r // n + s ∈ S} ≃ {x : ZMod r // x ∈ S} :=
  { toFun := fun s => ⟨n + s.1, s.2⟩
    invFun := fun x => ⟨x.1 - n, by simpa using x.2⟩
    left_inv := by
      intro x
      simp
    right_inv := by
      intro x
      simp }
  exact Nat.card_congr f

/-- The worst-case and average-case success fractions coincide exactly:
`|{s : n + s ∈ S}| / r = |S| / r`. -/
theorem zero_slack_frac (n : ZMod r) (S : Set (ZMod r)) :
    (Nat.card {s : ZMod r | n + s ∈ S} : ℚ) / (Fintype.card (ZMod r) : ℚ) =
      (Nat.card S : ℚ) / (Fintype.card (ZMod r) : ℚ) := by
  rw [zero_slack_card]

end ZMod

section Group

variable {G : Type*} [AddGroup G]

/-- If `i ≤ j` and `i • P = j • P`, then the intervening multiple vanishes. -/
lemma nsmul_sub_eq_zero_of_eq (P : G) {i j : ℕ} (hij : i • P = j • P) (hle : i ≤ j) :
    (j - i) • P = 0 := by
  have hj : i + (j - i) = j := Nat.add_sub_of_le hle
  have h1 : j • P = i • P + (j - i) • P := by
    calc
      j • P = (i + (j - i)) • P := by rw [hj]
      _ = i • P + (j - i) • P := by rw [add_nsmul]
  have h2 : i • P = i • P + (j - i) • P := hij.trans h1
  have h3 : i • P + 0 = i • P + (j - i) • P := by
    rw [add_zero]
    exact h2
  exact (add_left_cancel h3).symm

/-- The first `r` multiples of a point of exact order `r` are pairwise distinct. -/
theorem first_r_multiples_pairwise_distinct (P : G) {r : ℕ} (hr : 0 < r)
    (hP : addOrderOf P = r) :
    Function.Injective (fun k : Fin r => (k : ℕ) • P) := by
  intro i j hij
  rcases le_total i.val j.val with hle | hle
  · have hsub : (j.val - i.val) • P = 0 := nsmul_sub_eq_zero_of_eq P hij hle
    have hdvd0 : addOrderOf P ∣ j.val - i.val := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hsub
    have hdvd : r ∣ j.val - i.val := by
      rw [hP] at hdvd0
      exact hdvd0
    have hzero : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    apply Fin.ext
    omega
  · have hsub : (i.val - j.val) • P = 0 := nsmul_sub_eq_zero_of_eq P hij.symm hle
    have hdvd0 : addOrderOf P ∣ i.val - j.val := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hsub
    have hdvd : r ∣ i.val - j.val := by
      rw [hP] at hdvd0
      exact hdvd0
    have hzero : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    apply Fin.ext
    omega

end Group

end ECDLP.R1091.Blinding
