import Mathlib

def SatisfiesRecurrence (c s : List ℤ) : Prop :=
  ∀ i : ℕ, i + c.length < s.length →
    s.getD (i + c.length) 0 =
      ∑ j ∈ Finset.range c.length, c.getD j 0 * s.getD (i + j) 0

private theorem getD_of_take_eq
    {s t : List ℤ} {n i : ℕ}
    (hp : s.take n = t.take n) (hi : i < n) :
    s.getD i 0 = t.getD i 0 := by
  have h := congrArg (fun xs : List ℤ => xs[i]?) hp
  simp [hi] at h
  simpa only [List.getD_eq_getElem?_getD] using
    congrArg (fun x : Option ℤ => x.getD 0) h

theorem recurrence_one_step
    (c s t : List ℤ)
    (_hs : SatisfiesRecurrence c s)
    (ht : SatisfiesRecurrence c t)
    (hlen : c.length ≤ s.length)
    (hsize : t.length = s.length + 1)
    (hprefix : t.take s.length = s) :
    t.getLast! =
      ∑ j ∈ Finset.range c.length,
        c.getD j 0 * s.getD (s.length - c.length + j) 0 := by
  have hindex : s.length - c.length + c.length = s.length := by omega
  have hvalid : s.length - c.length + c.length < t.length := by omega
  have hrec := ht (s.length - c.length) hvalid
  have hlast : t.getLast! = t.getD s.length 0 := by
    have hlenlast : t.length - 1 = s.length := by omega
    rw [List.getLast!_eq_getElem!, hlenlast]
    simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [hindex] at hrec
  rw [hlast]
  calc
    t.getD s.length 0 =
        ∑ j ∈ Finset.range c.length,
          c.getD j 0 * t.getD (s.length - c.length + j) 0 := hrec
    _ = ∑ j ∈ Finset.range c.length,
          c.getD j 0 * s.getD (s.length - c.length + j) 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < c.length := Finset.mem_range.mp hj
      have hslot : s.length - c.length + j < s.length := by omega
      have hp : t.take s.length = s.take s.length := by simpa using hprefix
      rw [getD_of_take_eq hp hslot]

theorem recurrence_unique_continuation
    (c s t : List ℤ)
    (hs : SatisfiesRecurrence c s)
    (ht : SatisfiesRecurrence c t)
    (hlen : s.length = t.length)
    (hprefix : s.take c.length = t.take c.length) :
    s = t := by
  apply List.ext_getElem! hlen
  intro i
  by_cases hi : i < s.length
  · have hall : ∀ k : ℕ, k < s.length → s.getD k 0 = t.getD k 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        by_cases hsmall : k < c.length
        · exact getD_of_take_eq hprefix hsmall
        · have hcle : c.length ≤ k := by omega
          let start := k - c.length
          have hstart : start + c.length = k := by dsimp [start]; omega
          have hrecS := hs start (by omega)
          have hrecT := ht start (by omega)
          rw [hstart] at hrecS hrecT
          calc
            s.getD k 0 =
                ∑ j ∈ Finset.range c.length, c.getD j 0 * s.getD (start + j) 0 := hrecS
            _ = ∑ j ∈ Finset.range c.length, c.getD j 0 * t.getD (start + j) 0 := by
              apply Finset.sum_congr rfl
              intro j hj
              have hjlt : j < c.length := Finset.mem_range.mp hj
              rw [ih (start + j) (by omega) (by omega)]
            _ = t.getD k 0 := hrecT.symm
    simpa [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      using hall i hi
  · have htlen : t.length ≤ i := by omega
    have hsi : s[i]? = none := List.getElem?_eq_none (by omega)
    have hti : t[i]? = none := List.getElem?_eq_none htlen
    simp [List.getElem!_eq_getElem?_getD, hsi, hti]
