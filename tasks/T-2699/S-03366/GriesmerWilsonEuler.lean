import Mathlib

/-!
# Griesmer Residual-Code Puncturing Theorem (1960), Wilson's Iff Primality Theorem (1770),
# Euler's Quadratic-Residue Criterion (1748), & Extended Euclidean Modular Inverse in Lean 4 + Mathlib

Self-contained machine-checked formalization of four foundational coding-theory & number-theory
theorems:

1. **Griesmer Bound (IBM J. Res. Dev. 1960) Residual-Code Puncturing Theorem**:
   - **Residual Minimum-Distance Lower Bound (`griesmer_residual_distance`)**:
     over `Fin n → ZMod 2`, if `c0` has Hamming weight `d` (`S = {i | c0 i ≠ 0}`, `S.card = d`),
     and `x` satisfies `wt(x) ≥ d` and `wt(x + c0) ≥ d`, then on the punctured residual support
     `Sᶜ = {i | c0 i = 0}`, **`d ≤ 2 * wt_{Sᶜ}(x)`** (i.e., `(d + 1) / 2 ≤ wt_{Sᶜ}(x)` — the exact
     inductive step proving `n ≥ ∑_{i < k} ⌈d / 2^i⌉`!)!

2. **Wilson's If-and-Only-If Primality Theorem (Lagrange 1771 / Wilson 1770)**:
   - **Full Characterization (`wilson_prime_iff`)**:
     for EVERY integer `n ≥ 2`: **`Nat.Prime n ↔ ((n - 1).factorial : ZMod n) = -1`**!

3. **Euler's Quadratic-Residue Criterion (Euler 1748)**:
   - **Exact Residue / Non-Residue Dichotomy (`euler_criterion_dichotomy`)**:
     for ANY odd prime `p` (`p ≠ 2`) and ANY nonzero `a : ZMod p`:
     1. `a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1`;
     2. if `∃ s : ZMod p, s ^ 2 = a`, then `a ^ ((p - 1) / 2) = 1`;
     3. if `a ^ ((p - 1) / 2) = -1`, then `¬ ∃ s : ZMod p, s ^ 2 = a`!

4. **Extended Euclidean Algorithm Modular Inverse**:
   - **Canonical Bézout Inverse (`extended_euclid_mod_inv`)**:
     for ANY coprime `a, m : ℕ` (`m ≥ 2`), `u := ((Nat.gcdA a m % (m : ℤ) + m) % m).toNat`
     satisfies **`u < m ∧ (a * u) % m = 1`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace GriesmerWilsonEuler

/-! ### Section 1: Griesmer (1960) Residual-Code Puncturing Theorem -/

/-- Hamming weight of a binary vector `x : Fin n → ZMod 2` restricted to a coordinate subset `A`. -/
def wtOn {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ZMod 2) : ℕ :=
  (A.filter (fun i => x i ≠ 0)).card

/-- Full Hamming weight of `x : Fin n → ZMod 2`. -/
def binWt {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  wtOn Finset.univ x

/-- **Griesmer (1960) Residual-Code Puncturing Minimum-Distance Theorem**:
    let `c0 : Fin n → ZMod 2` have support `S = {i | c0 i ≠ 0}` of size `d` (`S.card = d`),
    and let `Sᶜ = {i | c0 i = 0}` be the remaining `n - d` residual coordinates.
    For ANY `x : Fin n → ZMod 2` with `d ≤ binWt x` and `d ≤ binWt (x + c0)`:
    1. `wtOn S x + wtOn S (x + c0) = d` (complementarity on `S`),
    2. `wtOn Sᶜ (x + c0) = wtOn Sᶜ x` (invariance on `Sᶜ`), AND
    3. **`d ≤ 2 * wtOn Sᶜ x`** (equivalently `(d + 1) / 2 ≤ wtOn Sᶜ x`, the exact Griesmer step)! -/
theorem griesmer_residual_distance {n d : ℕ} (c0 x : Fin n → ZMod 2)
    (hc0 : binWt c0 = d) (hx : d ≤ binWt x) (hxc : d ≤ binWt (x + c0)) :
    let S := Finset.univ.filter (fun i : Fin n => c0 i ≠ 0)
    let Sc := Finset.univ.filter (fun i : Fin n => c0 i = 0)
    wtOn S x + wtOn S (x + c0) = d ∧
    wtOn Sc (x + c0) = wtOn Sc x ∧
    d ≤ 2 * wtOn Sc x ∧ (d + 1) / 2 ≤ wtOn Sc x := by
  intro S Sc
  have hS_card : S.card = d := hc0
  have hsplit : ∀ v : Fin n → ZMod 2, binWt v = wtOn S v + wtOn Sc v := by
    intro v
    unfold binWt wtOn
    have hdisj : Disjoint (S.filter (fun i => v i ≠ 0)) (Sc.filter (fun i => v i ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S, Sc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.1 h2.1
    have hunion : S.filter (fun i => v i ≠ 0) ∪ Sc.filter (fun i => v i ≠ 0) =
        Finset.univ.filter (fun i => v i ≠ 0) := by
      ext i
      simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    have hlt := a.val_lt
    have hv : a.val = 0 ∨ a.val = 1 := by omega
    rcases hv with h0 | h1
    · left; rw [← ZMod.natCast_zmod_val a, h0]; rfl
    · right; rw [← ZMod.natCast_zmod_val a, h1]; rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hcomp : wtOn S x + wtOn S (x + c0) = d := by
    unfold wtOn
    have hdisj : Disjoint (S.filter (fun i => x i ≠ 0)) (S.filter (fun i => (x + c0) i ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at h1 h2
      have hxi := h1.2
      have hci := h1.1
      have hsum := h2.2
      rcases hz2 (x i) with hx0 | hx1 <;> rcases hz2 (c0 i) with hc0i | hc1i <;>
        simp_all [h11]
    have hunion : S.filter (fun i => x i ≠ 0) ∪ S.filter (fun i => (x + c0) i ≠ 0) = S := by
      ext i
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      · intro hc
        rcases hz2 (x i) with hx0 | hx1 <;> rcases hz2 (c0 i) with hc0i | hc1i <;>
          simp_all
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
  have hSc_eq : wtOn Sc (x + c0) = wtOn Sc x := by
    unfold wtOn
    congr 1
    ext i
    simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    constructor <;> (rintro ⟨hc, hv⟩; refine ⟨hc, ?_⟩; simpa [hc] using hv)
  have h1 := hsplit x
  have h2 := hsplit (x + c0)
  have h2d : d ≤ 2 * wtOn Sc x := by omega
  exact ⟨hcomp, hSc_eq, h2d, by omega⟩

/-! ### Section 2: Wilson's If-and-Only-If Primality Theorem (1770) -/

/-- **Wilson's If-and-Only-If Primality Criterion (1770 / 1771)**:
    for EVERY integer `n ≥ 2`, `Nat.Prime n ↔ ((n - 1).factorial : ZMod n) = -1`! -/
theorem wilson_prime_iff (n : ℕ) (hn : 2 ≤ n) :
    Nat.Prime n ↔ ((n - 1).factorial : ZMod n) = -1 := by
  constructor
  · intro hp
    have : Fact n.Prime := ⟨hp⟩
    exact ZMod.wilsons_lemma n
  · intro hwil
    by_contra hnotp
    have hn_ne1 : n ≠ 1 := by omega
    set d := n.minFac
    have hd_prime : Nat.Prime d := Nat.minFac_prime hn_ne1
    have hd_dvd_n : d ∣ n := Nat.minFac_dvd n
    have hd_lt_n : d < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [← heq] at hnotp; exact hnotp hd_prime)
    have hd_dvd_fac : d ∣ (n - 1).factorial :=
      Nat.dvd_factorial hd_prime.pos (by omega)
    have hzero : (((n - 1).factorial + 1 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hwil, neg_add_cancel]
    have hn_dvd : n ∣ (n - 1).factorial + 1 := (ZMod.natCast_eq_zero_iff _ n).mp hzero
    have hd_dvd_succ : d ∣ (n - 1).factorial + 1 := dvd_trans hd_dvd_n hn_dvd
    have hd_dvd_one : d ∣ 1 := (Nat.dvd_add_right hd_dvd_fac).mp hd_dvd_succ
    have := hd_prime.two_le
    have := Nat.le_of_dvd (by omega) hd_dvd_one
    omega

/-! ### Section 3: Euler's Quadratic-Residue Criterion (1748) -/

/-- **Euler's Quadratic-Residue Criterion (1748)**:
    for ANY odd prime `p` (`p ≠ 2`) and ANY nonzero `a : ZMod p`:
    1. `a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1`;
    2. if `∃ s : ZMod p, s ^ 2 = a`, then `a ^ ((p - 1) / 2) = 1`;
    3. if `a ^ ((p - 1) / 2) = -1`, then `¬ ∃ s : ZMod p, s ^ 2 = a`! -/
theorem euler_criterion_dichotomy (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (a : ZMod p) (ha : a ≠ 0) :
    (a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1) ∧
    ((∃ s : ZMod p, s ^ 2 = a) → a ^ ((p - 1) / 2) = 1) ∧
    (a ^ ((p - 1) / 2) = -1 → ¬ ∃ s : ZMod p, s ^ 2 = a) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h2div : 2 * ((p - 1) / 2) = p - 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro hEq
    have h2z : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [hEq]
        _ = 0 := by ring
    have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    have := hp.two_le
    have := Nat.le_of_dvd (by omega) hpdvd2
    omega
  have hdich : a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1 := by
    apply sq_eq_one_iff.mp
    rw [← pow_mul, mul_comm ((p - 1) / 2) 2, h2div]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hqr : (∃ s : ZMod p, s ^ 2 = a) → a ^ ((p - 1) / 2) = 1 := by
    rintro ⟨s, rfl⟩
    have hs : s ≠ 0 := by intro h0; subst h0; simp at ha
    rw [← pow_mul, h2div]
    exact ZMod.pow_card_sub_one_eq_one hs
  refine ⟨hdich, hqr, fun hm1 hex => hneg1_ne1 (hm1.symm.trans (hqr hex))⟩

/-! ### Section 4: Extended Euclidean Algorithm Modular Inverse -/

/-- **Extended Euclidean Algorithm Canonical Modular Inverse**:
    for ANY coprime `a, m : ℕ` with `2 ≤ m`, `u := ((Nat.gcdA a m % (m : ℤ) + m) % m).toNat`
    satisfies **`u < m ∧ (a * u) % m = 1`**! -/
theorem extended_euclid_mod_inv (a m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime a m) :
    let u : ℕ := ((Nat.gcdA a m % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat
    u < m ∧ (a * u) % m = 1 := by
  intro u
  have hmpos : (0 : ℤ) < (m : ℤ) := by omega
  have hmod_nonneg : 0 ≤ (Nat.gcdA a m % (m : ℤ) + (m : ℤ)) % (m : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hmpos)
  have hmod_lt : (Nat.gcdA a m % (m : ℤ) + (m : ℤ)) % (m : ℤ) < (m : ℤ) :=
    Int.emod_lt_of_pos _ hmpos
  have hu_cast : (u : ℤ) = (Nat.gcdA a m % (m : ℤ) + (m : ℤ)) % (m : ℤ) :=
    Int.toNat_of_nonneg hmod_nonneg
  have hu_lt : u < m := by omega
  have hbez : (a : ℤ) * Nat.gcdA a m + (m : ℤ) * Nat.gcdB a m = 1 := by
    have h := Nat.gcd_eq_gcd_ab a m
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  have : NeZero m := ⟨by omega⟩
  have huz : (u : ZMod m) = (Nat.gcdA a m : ZMod m) := by
    have h1 : ((u : ℤ) : ZMod m) = (((Nat.gcdA a m % (m : ℤ) + (m : ℤ)) % (m : ℤ)) : ZMod m) := by
      rw [hu_cast]
    simp only [Int.cast_natCast, ZMod.intCast_mod, Int.cast_add, ZMod.natCast_self, add_zero] at h1
    exact h1
  have hmulz : ((a * u : ℕ) : ZMod m) = 1 := by
    rw [Nat.cast_mul, huz]
    have hbz := congrArg (Int.cast : ℤ → ZMod m) hbez
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
               Int.cast_one] at hbz
    exact hbz
  have : Fact (1 < m) := ⟨by omega⟩
  have hval := congrArg ZMod.val hmulz
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact ⟨hu_lt, hval⟩

end GriesmerWilsonEuler
