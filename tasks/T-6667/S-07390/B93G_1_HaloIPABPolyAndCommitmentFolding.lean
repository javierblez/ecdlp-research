import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B93G_1

def bitProd {F : Type*} [CommRing F] (d : ℕ) (u : ℕ → F) (k : ℕ) : F :=
  ∏ j ∈ Finset.range d, if (k / 2 ^ j) % 2 = 1 then u j else 1

/-- `Halo` Inner-Product Accumulator (`IPA`): Succinct `O(log N)` `b`-Polynomial Factorization,
    Round Commitment Folding & `m`-Instance Linear Accumulation Theorem (Bowe-Grigg-Hopwood, 2019). -/
theorem halo_ipa_bpoly_and_commitment_folding
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (d : ℕ) (u : ℕ → F) (x : F),
      (∑ k ∈ Finset.range (2 ^ d), bitProd d u k * x ^ k) =
      ∏ j ∈ Finset.range d, (1 + u j * x ^ (2 ^ j))) ∧
    (∀ (M : ℕ) (u u_inv : F) (a_lo a_hi : ℕ → F) (G_lo G_hi : ℕ → Gp),
      u * u_inv = 1 →
      let P := ∑ j ∈ Finset.range M, (smul (a_lo j) (G_lo j) + smul (a_hi j) (G_hi j))
      let L := ∑ j ∈ Finset.range M, smul (a_lo j) (G_hi j)
      let R := ∑ j ∈ Finset.range M, smul (a_hi j) (G_lo j)
      (∑ j ∈ Finset.range M, smul (a_lo j * u + a_hi j * u_inv) (smul u_inv (G_lo j) + smul u (G_hi j))) =
        P + smul (u ^ 2) L + smul (u_inv ^ 2) R) ∧
    (∀ (m N : ℕ) (r : F) (s : ℕ → ℕ → F) (H : ℕ → Gp),
      (∑ i ∈ Finset.range m, smul (r ^ i) (∑ k ∈ Finset.range N, smul (s i k) (H k))) =
      ∑ k ∈ Finset.range N, smul (∑ i ∈ Finset.range m, r ^ i * s i k) (H k)) := by
  have htwo_pos : ∀ n : ℕ, 0 < 2 ^ n := fun n => by
    induction n with
    | zero => omega
    | succ k ih => rw [pow_succ]; omega
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ c : F, smul c 0 = 0 := fun c => by
    have h := haddR c 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul c 0) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (M : ℕ) (c : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (c i) P) = smul (∑ i ∈ Finset.range M, c i) P := by
    intro M c P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsumR : ∀ (M : ℕ) (c : F) (f : ℕ → Gp),
      smul c (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range M, smul c (f i) := by
    intro M c f
    induction M with
    | zero => simp [hzeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, haddR, ih]
  have hsum_commG : ∀ (A B : ℕ) (g : ℕ → ℕ → Gp),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, g i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, g i j := by
    intro A B g
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro d u x
    induction d with
    | zero => simp [bitProd]
    | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow, Finset.sum_range_add, Finset.prod_range_succ, ← ih]
      have hleft : (∑ k ∈ Finset.range (2 ^ d), bitProd (d + 1) u k * x ^ k) =
          ∑ k ∈ Finset.range (2 ^ d), bitProd d u k * x ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < 2 ^ d := Finset.mem_range.mp hk
        unfold bitProd
        rw [Finset.prod_range_succ, Nat.div_eq_of_lt hlt]
        simp
      have hright : (∑ k ∈ Finset.range (2 ^ d), bitProd (d + 1) u (2 ^ d + k) * x ^ (2 ^ d + k)) =
          (∑ k ∈ Finset.range (2 ^ d), bitProd d u k * x ^ k) * (u d * x ^ (2 ^ d)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < 2 ^ d := Finset.mem_range.mp hk
        have hbp : bitProd (d + 1) u (2 ^ d + k) = bitProd d u k * u d := by
          unfold bitProd
          rw [Finset.prod_range_succ]
          have htop : (2 ^ d + k) / 2 ^ d = 1 := by
            have heq : 2 ^ d + k = k + 2 ^ d * 1 := by ring
            rw [heq, Nat.add_mul_div_left k 1 (htwo_pos d), Nat.div_eq_of_lt hlt]
          have hlow : (∏ r ∈ Finset.range d, if ((2 ^ d + k) / 2 ^ r) % 2 = 1 then u r else 1) =
              ∏ r ∈ Finset.range d, if (k / 2 ^ r) % 2 = 1 then u r else 1 := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hrl : r < d := Finset.mem_range.mp hr
            have hdiv_pow : 2 ^ d = 2 ^ r * (2 * 2 ^ (d - r - 1)) := by
              have hexp : d = r + (1 + (d - r - 1)) := by omega
              conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
            have hrew : 2 ^ d + k = k + 2 ^ r * (2 * 2 ^ (d - r - 1)) := by rw [hdiv_pow]; ring
            have hq : (2 ^ d + k) / 2 ^ r = k / 2 ^ r + 2 * 2 ^ (d - r - 1) := by
              rw [hrew, Nat.add_mul_div_left k (2 * 2 ^ (d - r - 1)) (htwo_pos r)]
            have hmod : ((2 ^ d + k) / 2 ^ r) % 2 = (k / 2 ^ r) % 2 := by rw [hq]; omega
            rw [hmod]
          rw [hlow, htop]
          simp
        rw [hbp, pow_add]
        ring
      rw [hleft, hright]
      ring
  · intro M u u_inv a_lo a_hi G_lo G_hi huinv P L R
    dsimp only [P, L, R]
    rw [hsumR, hsumR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [haddR, ← hmul, ← hmul, ← hmul, ← hmul]
    have h1 : (a_lo j * u + a_hi j * u_inv) * u_inv = a_lo j + u_inv ^ 2 * a_hi j := by
      calc (a_lo j * u + a_hi j * u_inv) * u_inv
          = a_lo j * (u * u_inv) + u_inv ^ 2 * a_hi j := by ring
        _ = a_lo j + u_inv ^ 2 * a_hi j := by rw [huinv, mul_one]
    have h2 : (a_lo j * u + a_hi j * u_inv) * u = u ^ 2 * a_lo j + a_hi j := by
      calc (a_lo j * u + a_hi j * u_inv) * u
          = u ^ 2 * a_lo j + a_hi j * (u * u_inv) := by ring
        _ = u ^ 2 * a_lo j + a_hi j := by rw [huinv, mul_one]
    rw [h1, h2, haddL, haddL]
    abel
  · intro m N r s H
    have h1 : (∑ i ∈ Finset.range m, smul (r ^ i) (∑ k ∈ Finset.range N, smul (s i k) (H k))) =
        ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range N, smul (r ^ i * s i k) (H k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsumR]
      refine Finset.sum_congr rfl fun k _ => (hmul (r ^ i) (s i k) (H k)).symm
    rw [h1, hsum_commG]
    refine Finset.sum_congr rfl fun k _ => hsumL m (fun i => r ^ i * s i k) (H k)

end B93G_1
