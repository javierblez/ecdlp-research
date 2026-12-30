import Mathlib


/-!
# Pohlig-Hellman prime-order irreducibility barrier

This file develops the group-theoretic core of the Pohlig-Hellman reduction in the
prime-order case.  It proves:

1. for a prime `r`, every additive subgroup of `ZMod r` is either `⊥` or `⊤`;
2. for a prime `r` and `1 ≤ m < r`, every additive homomorphism
   `ZMod r →+ ZMod m` is identically zero;
3. consequently there is no non-trivial Pohlig-Hellman projection from a
   prime-order cyclic group onto a strictly smaller cyclic group.

The proof uses the standard coprime-order vanishing argument and the fact that a
nonzero element of `ZMod r` generates the additive group when `r` is prime.
All proofs are kernel-checked with only the standard Lean/Mathlib axioms.
-/

namespace ECDLP.PohligHellmanPrime

/-- If `G` is a finite additive group of prime order `r`, `H` is a finite
additive group whose order is coprime to `r`, and `f : G →+ H`, then `f = 0`.

This is the coprime-order vanishing theorem used below.  The proof is the
standard order calculation: for every `x`, the order of `f x` divides the order
of `x` (which divides `r`) and also divides `Nat.card H`; coprimality forces it
to be `1`, hence `f x = 0`. -/
theorem hom_zero_of_coprime_orders
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H]
    (r : ℕ) (_hr : r.Prime) (hG : Nat.card G = r)
    (hcop : Nat.Coprime r (Nat.card H))
    (f : G →+ H) :
    f = 0 := by
  ext x
  have hxG : addOrderOf x ∣ r := by
    rw [← hG]
    exact addOrderOf_dvd_natCard x
  have hxH : addOrderOf (f x) ∣ Nat.card H :=
    addOrderOf_dvd_natCard (f x)
  have hfx_dvd_x : addOrderOf (f x) ∣ addOrderOf x :=
    addOrderOf_map_dvd f x
  have hfx_dvd_r : addOrderOf (f x) ∣ r := dvd_trans hfx_dvd_x hxG
  have hfx_dvd_gcd : addOrderOf (f x) ∣ Nat.gcd r (Nat.card H) :=
    Nat.dvd_gcd hfx_dvd_r hxH
  have hgcd : Nat.gcd r (Nat.card H) = 1 := hcop.gcd_eq_one
  have horder_one : addOrderOf (f x) = 1 :=
    Nat.dvd_one.mp (hgcd ▸ hfx_dvd_gcd)
  exact AddMonoid.addOrderOf_eq_one_iff.mp horder_one

/-- If `r` is prime and `x ≠ 0` in `ZMod r`, then the additive order of `x`
is exactly `r`. -/
theorem order_eq_prime_of_ne_zero (r : ℕ) (hr : r.Prime) (x : ZMod r) (hx : x ≠ 0) :
    addOrderOf x = r := by
  letI : NeZero r := ⟨hr.ne_zero⟩
  have hord : addOrderOf x ∣ r := by
    have hzero : r • x = 0 := by
      rw [nsmul_eq_mul]
      simp
    exact (addOrderOf_dvd_iff_nsmul_eq_zero (x := x)).mpr hzero
  have hne1 : addOrderOf x ≠ 1 := by
    intro h
    apply hx
    exact (AddMonoid.addOrderOf_eq_one_iff.mp h)
  exact (Nat.dvd_prime hr).mp hord |>.elim (False.elim ∘ hne1) id

/-- If `b ≤ a` and `a • x = b • x`, then `(a - b) • x = 0`. -/
theorem sub_smul_eq_zero_of_eq (x : ZMod r) {a b : ℕ} (hle : b ≤ a)
    (h : a • x = b • x) : (a - b) • x = 0 := by
  have hsplit : a = b + (a - b) := (Nat.add_sub_of_le hle).symm
  rw [hsplit, add_smul] at h
  have h' : b • x + (a - b) • x = b • x + 0 := by simpa using h
  exact add_left_cancel h'

/-- The map `n ↦ n • x` from `Fin r` to `ZMod r` is injective when `r` is prime
and `x ≠ 0`. -/
theorem fin_map_injective (r : ℕ) (hr : r.Prime) (x : ZMod r) (hx : x ≠ 0) :
    Function.Injective (fun n : Fin r => (n : ℕ) • x) := by
  intro n m h
  have horder : addOrderOf x = r := order_eq_prime_of_ne_zero r hr x hx
  have hn : (n : ℕ) < r := n.isLt
  have hm : (m : ℕ) < r := m.isLt
  by_cases hlt : (n : ℕ) < (m : ℕ)
  · have hle : (n : ℕ) ≤ (m : ℕ) := le_of_lt hlt
    have hsub : ((m : ℕ) - (n : ℕ)) • x = 0 :=
      sub_smul_eq_zero_of_eq x hle h.symm
    let d : ℕ := (m : ℕ) - (n : ℕ)
    have hsubd : d • x = 0 := by simpa [d] using hsub
    have hdvd : addOrderOf x ∣ d :=
      (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := d)).mpr hsubd
    have hlt' : d < r := by omega
    have hpos : 0 < d := by omega
    have hr_dvd : r ∣ d := by simpa [horder] using hdvd
    exact False.elim (Nat.not_dvd_of_pos_of_lt hpos hlt' hr_dvd)
  · have hle : (m : ℕ) ≤ (n : ℕ) := by omega
    by_cases heq : (n : ℕ) = (m : ℕ)
    · exact Fin.ext heq
    · have hlt' : (m : ℕ) < (n : ℕ) := by omega
      have hsub : ((n : ℕ) - (m : ℕ)) • x = 0 :=
        sub_smul_eq_zero_of_eq x hle h
      let d : ℕ := (n : ℕ) - (m : ℕ)
      have hsubd : d • x = 0 := by simpa [d] using hsub
      have hdvd : addOrderOf x ∣ d :=
        (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := d)).mpr hsubd
      have hlt'' : d < r := by omega
      have hpos : 0 < d := by omega
      have hr_dvd : r ∣ d := by simpa [horder] using hdvd
      exfalso
      exact Nat.not_dvd_of_pos_of_lt hpos hlt'' hr_dvd

/-- (1) If `r` is prime, every additive subgroup of `ZMod r` is either `⊥` or `⊤`. -/
theorem add_subgroup_zmod_prime_dichotomy (r : ℕ) (hr : r.Prime)
    (H : AddSubgroup (ZMod r)) :
    H = ⊥ ∨ H = ⊤ := by
  letI : NeZero r := ⟨hr.ne_zero⟩
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxH, hx0⟩ : ∃ x : ZMod r, x ∈ H ∧ x ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext y
      constructor
      · intro hy
        exact h y hy
      · intro hy
        have hy0 : y = 0 := by simpa using hy
        rw [hy0]
        exact H.zero_mem
    have hinj : Function.Injective (fun n : Fin r => (n : ℕ) • x) :=
      fin_map_injective r hr x hx0
    have hcard : (Finset.univ.image (fun n : Fin r => (n : ℕ) • x)).card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      simp
    have himage : (Finset.univ.image (fun n : Fin r => (n : ℕ) • x)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        exact Finset.mem_univ y
      · rw [hcard, Finset.card_univ]
        simp
    have htop : H = ⊤ := by
      ext y
      constructor
      · intro _
        trivial
      · intro _
        have hyimg : y ∈ Finset.univ.image (fun n : Fin r => (n : ℕ) • x) := by
          rw [himage]
          simp
        rcases Finset.mem_image.mp hyimg with ⟨n, -, rfl⟩
        exact H.nsmul_mem hxH n
    exact htop

/-- If `r` is prime and `1 ≤ m < r`, then `r` and `m` are coprime. -/
theorem coprime_prime_lt (r m : ℕ) (hr : r.Prime) (hm : 1 ≤ m) (hlt : m < r) :
    Nat.Coprime r m := by
  exact (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hlt))

/-- (2) If `r` is prime and `1 ≤ m < r`, every additive homomorphism
`ZMod r →+ ZMod m` is identically zero. -/
theorem hom_zmod_eq_zero_of_prime_lt
    (r m : ℕ) (hr : r.Prime) (hm : 1 ≤ m) (hlt : m < r)
    (φ : ZMod r →+ ZMod m) :
    ∀ x, φ x = 0 := by
  letI : NeZero r := ⟨hr.ne_zero⟩
  letI : NeZero m := ⟨by omega⟩
  have hG : Nat.card (ZMod r) = r := Nat.card_zmod r
  have hH : Nat.card (ZMod m) = m := Nat.card_zmod m
  have hcop : Nat.Coprime r m := coprime_prime_lt r m hr hm hlt
  have hcop' : Nat.Coprime r (Nat.card (ZMod m)) := by simpa [hH] using hcop
  have hzero := hom_zero_of_coprime_orders r hr hG hcop' φ
  intro x
  have := congrArg (fun f : ZMod r →+ ZMod m => f x) hzero
  simpa using this

/-- (3) There is no non-trivial Pohlig-Hellman projection from a prime-order
cyclic group to a strictly smaller cyclic group: any such additive homomorphism
is the zero map. -/
theorem no_nontrivial_pohlig_hellmann_projection
    (r m : ℕ) (hr : r.Prime) (hm : 1 ≤ m) (hlt : m < r)
    (φ : ZMod r →+ ZMod m) :
    φ = 0 := by
  ext x
  exact hom_zmod_eq_zero_of_prime_lt r m hr hm hlt φ x

end ECDLP.PohligHellmanPrime
