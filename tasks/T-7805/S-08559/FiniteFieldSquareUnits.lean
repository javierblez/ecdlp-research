import Mathlib

open scoped Classical

namespace FiniteFieldSquareUnits

lemma one_ne_neg_one_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (1 : (ZMod p)ˣ) ≠ -1 := by
  intro h
  have hval : (1 : ZMod p) = -1 := by
    simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
  have h2 : (2 : ZMod p) = 0 := by
    have hadd := congrArg (fun x : ZMod p => x + 1) hval
    rw [show (2 : ZMod p) = 1 + 1 by norm_num]
    simpa using hadd
  have hdvd : p ∣ 2 := by
    have hzero : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
    exact (ZMod.natCast_eq_zero_iff 2 p).mp hzero
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h1 | h2p
  · exact hp.out.ne_one h1
  · exact hp2 h2p

lemma mem_ker_pow_two_iff {p : ℕ} [hp : Fact p.Prime]
    (u : (ZMod p)ˣ) :
    u ∈ (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker ↔ u = 1 ∨ u = -1 := by
  rw [MonoidHom.mem_ker]
  change u ^ 2 = 1 ↔ u = 1 ∨ u = -1
  constructor
  · intro h
    have hv : ((u : ZMod p)) ^ 2 = 1 := by
      simpa using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h
    rcases (sq_eq_one_iff.mp hv) with h1 | hm1
    · left
      exact Units.ext (by simpa using h1)
    · right
      exact Units.ext (by simpa using hm1)
  · rintro (rfl | hm1)
    · simp
    · subst hm1
      simp

noncomputable def kerSqEquivFinTwo {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker ≃ Fin 2 :=
  (Equiv.ofBijective
    (fun i : Fin 2 =>
      if i = (0 : Fin 2) then
        (⟨(1 : (ZMod p)ˣ), (mem_ker_pow_two_iff (1 : (ZMod p)ˣ)).mpr (Or.inl rfl)⟩ :
          (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker)
      else
        (⟨(-1 : (ZMod p)ˣ), (mem_ker_pow_two_iff (-1 : (ZMod p)ˣ)).mpr (Or.inr rfl)⟩ :
          (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker))
    (by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        all_goals first
          | exact (one_ne_neg_one_zmod hp2) hij
          | exact (one_ne_neg_one_zmod hp2) hij.symm
      · intro u
        rcases (mem_ker_pow_two_iff u.1).mp u.2 with h1 | hm1
        · refine ⟨(0 : Fin 2), ?_⟩
          apply Subtype.ext
          simpa using h1.symm
        · refine ⟨(1 : Fin 2), ?_⟩
          apply Subtype.ext
          simpa using hm1.symm)).symm

theorem card_ker_sq_eq_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Fintype.card (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).ker = 2 := by
  classical
  rw [Fintype.card_congr (kerSqEquivFinTwo hp2)]
  simp

noncomputable def rangeSqEquivSquareUnits {p : ℕ} [hp : Fact p.Prime] :
    (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range ≃
      {u : (ZMod p)ˣ // IsSquare u} :=
  { toFun := fun u =>
      ⟨u.1, by
        rcases u.2 with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hval : x * x = u.1 := by
          have hx' : x ^ 2 = u.1 := by simpa [powMonoidHom] using hx
          simpa [pow_two] using hx'
        exact hval.symm⟩
    invFun := fun u =>
      ⟨u.1, by
        rcases u.2 with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hval : x * x = u.1 := by
          have hx' : u.1 = x * x := hx
          exact hx'.symm
        simpa [powMonoidHom, pow_two] using hval⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem card_range_sq {p : ℕ} [hp : Fact p.Prime] :
    Fintype.card (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range =
      Fintype.card {u : (ZMod p)ˣ // IsSquare u} := by
  classical
  exact Fintype.card_congr (rangeSqEquivSquareUnits (p := p))

theorem two_mul_card_squareUnits_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    2 * Fintype.card {u : (ZMod p)ˣ // IsSquare u} = p - 1 := by
  classical
  have h := Subgroup.card_ker_mul_card_range
    (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h
  rw [card_ker_sq_eq_two hp2] at h
  have hunits : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  rw [hunits] at h
  rw [← card_range_sq (p := p)]
  exact h

theorem card_squareUnits_eq_half {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Fintype.card {u : (ZMod p)ˣ // IsSquare u} = (p - 1) / 2 := by
  have h := two_mul_card_squareUnits_eq hp2
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rcases hodd with ⟨k, hk⟩
  have hp1 : p - 1 = 2 * k := by omega
  have h' : 2 * Fintype.card {u : (ZMod p)ˣ // IsSquare u} = 2 * k := by
    rw [h, hp1]
  have hcard : Fintype.card {u : (ZMod p)ˣ // IsSquare u} = k := by omega
  have hdiv : (p - 1) / 2 = k := by
    rw [hp1]
    exact Nat.mul_div_cancel_left k (by norm_num)
  rw [hcard, hdiv]

end FiniteFieldSquareUnits
