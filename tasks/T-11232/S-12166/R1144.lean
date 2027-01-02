import Mathlib.Tactic

/-!
# R1144: Schnorr special-soundness extraction and rewinding work collapse
(`ECDLP.R1144.H1`, `H2`, `H3`, composed `main`)

## Target setting

For an arbitrary prime-order subgroup `<P>` of prime order `r` in
`E(F_p) : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 != 0 (mod p)`) with target `Q = [n] P`, two accepting
Schnorr transcripts sharing commitment nonce `k` satisfy the extraction
identity (`H1`).

A Pointcheval-Stern / Bellare-Neven forking-lemma reduction turns a
Schnorr prover/forger with per-run work `W_adv`, rewinding multiplier `K`,
and extraction overhead `C_ext` into an ECDLP solver with total work
`W_tot <= K W_adv + C_ext`.  Under the supplied classical subgroup work
floor `r <= c W_tot^2`, `H2` transfers the floor to
`r <= c (K W_adv + C_ext)^2` and, when `C_ext <= K W_adv`, to
`r <= 4 c K^2 W_adv^2`.

Finally `H3` treats constant rewind `K <= k0`: it gives
`r <= 4 c k0^2 W_adv^2` and collapses at `k0 = 1` to
`r <= 4 c W_adv^2`.  `main` composes `H1`, `H2`, `H3`.

The arithmetic is purely algebraic/monotone; the generic-group work floor
is an explicit hypothesis, not proved here.

Evidence label: **proved** algebraic reduction and work-conservation
statements (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1144

/-- Parameters of an admissible prime-order subgroup `<P>` of order `r`
on `E/F_p : y^2 = x^3 + a x + b`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- `ECDLP.R1144.H1`: lossless Schnorr special-soundness extraction
modulo `r`. -/
theorem H1 (r k n c1 s1 c2 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + c1 * n))
    (h2 : r ∣ s2 - (k + c2 * n))
    (h3 : r ∣ (c2 - c1) * dinv - 1) :
    r ∣ (s2 - s1) - (c2 - c1) * n ∧
      r ∣ (s2 - s1) * dinv - n := by
  have hdiff : r ∣ (s2 - s1) - (c2 - c1) * n := by
    have hlin :
        (s2 - (k + c2 * n)) - (s1 - (k + c1 * n)) =
          (s2 - s1) - (c2 - c1) * n := by
      ring
    have hd : r ∣ (s2 - (k + c2 * n)) - (s1 - (k + c1 * n)) :=
      dvd_sub h2 h1
    rwa [hlin] at hd
  refine ⟨hdiff, ?_⟩
  have hid :
      (s2 - s1) * dinv - n =
        ((s2 - s1) - (c2 - c1) * n) * dinv +
          n * ((c2 - c1) * dinv - 1) := by
    ring
  have hcomb :
      r ∣ ((s2 - s1) - (c2 - c1) * n) * dinv +
          n * ((c2 - c1) * dinv - 1) :=
    dvd_add (dvd_mul_of_dvd_left hdiff dinv) (dvd_mul_of_dvd_right h3 n)
  rwa [← hid] at hcomb

/-- Recovered-witness congruence form `n ≡ (s2 - s1) * dinv (mod r)`. -/
theorem extracted_witness_form (r k n c1 s1 c2 s2 dinv : Int)
    (h1 : r ∣ s1 - (k + c1 * n))
    (h2 : r ∣ s2 - (k + c2 * n))
    (h3 : r ∣ (c2 - c1) * dinv - 1) :
    r ∣ n - (s2 - s1) * dinv := by
  have h := (H1 r k n c1 s1 c2 s2 dinv h1 h2 h3).2
  have heq : n - (s2 - s1) * dinv = -((s2 - s1) * dinv - n) := by
    ring
  rw [heq]
  exact dvd_neg.mpr h

/-- `ECDLP.R1144.H2`: Forking-Lemma rewinding and work conservation. -/
theorem H2 (r c K W_adv C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_adv + C_ext) :
    r <= c * (K * W_adv + C_ext) ^ 2 ∧
      (C_ext <= K * W_adv → r <= 4 * c * K ^ 2 * W_adv ^ 2) := by
  have hSq : W_tot ^ 2 <= (K * W_adv + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hMul : c * W_tot ^ 2 <= c * (K * W_adv + C_ext) ^ 2 :=
    Nat.mul_le_mul_left c hSq
  have hGeneral : r <= c * (K * W_adv + C_ext) ^ 2 :=
    le_trans hFloor hMul
  have hCollapse : C_ext <= K * W_adv →
      r <= 4 * c * K ^ 2 * W_adv ^ 2 := by
    intro hCext
    have hSum : K * W_adv + C_ext <= K * W_adv + K * W_adv :=
      Nat.add_le_add_left hCext (K * W_adv)
    have hSumEq : K * W_adv + K * W_adv = 2 * K * W_adv := by ring
    have hSumLe : K * W_adv + C_ext <= 2 * K * W_adv := by
      rwa [hSumEq] at hSum
    have hWork : W_tot <= 2 * K * W_adv := le_trans hTot hSumLe
    have hSq2 : W_tot ^ 2 <= (2 * K * W_adv) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    have hMul2 : c * W_tot ^ 2 <= c * (2 * K * W_adv) ^ 2 :=
      Nat.mul_le_mul_left c hSq2
    have hEq : c * (2 * K * W_adv) ^ 2 = 4 * c * K ^ 2 * W_adv ^ 2 := by
      ring
    have hFinal : r <= c * (2 * K * W_adv) ^ 2 := le_trans hFloor hMul2
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- `ECDLP.R1144.H3`: constant-rewind collapse. -/
theorem H3 (r c k0 K W_adv : Nat)
    (hK : K <= k0)
    (hBound : r <= 4 * c * K ^ 2 * W_adv ^ 2) :
    r <= 4 * c * k0 ^ 2 * W_adv ^ 2 ∧
      (k0 = 1 → r <= 4 * c * W_adv ^ 2) := by
  have hKsq : K ^ 2 <= k0 ^ 2 := Nat.pow_le_pow_left hK 2
  have hMul : 4 * c * K ^ 2 * W_adv ^ 2 <=
      4 * c * k0 ^ 2 * W_adv ^ 2 := by
    have h1 : 4 * c * K ^ 2 <= 4 * c * k0 ^ 2 :=
      Nat.mul_le_mul_left (4 * c) hKsq
    exact Nat.mul_le_mul_right (W_adv ^ 2) h1
  have hFirst : r <= 4 * c * k0 ^ 2 * W_adv ^ 2 :=
    le_trans hBound hMul
  have hCollapse : k0 = 1 → r <= 4 * c * W_adv ^ 2 := by
    intro hk0
    subst hk0
    simpa using hFirst
  exact ⟨hFirst, hCollapse⟩

/-- Composed `ECDLP.R1144.main`: `H1` extraction together with the
`H2`/`H3` constant-rewind collapse. -/
theorem main
    (r c k0 K W_adv C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_adv + C_ext)
    (hCext : C_ext <= K * W_adv)
    (hK : K <= k0)
    (rm k n c1 s1 c2 s2 dinv : Int)
    (h1 : rm ∣ s1 - (k + c1 * n))
    (h2 : rm ∣ s2 - (k + c2 * n))
    (h3 : rm ∣ (c2 - c1) * dinv - 1) :
    (rm ∣ (s2 - s1) - (c2 - c1) * n ∧
      rm ∣ (s2 - s1) * dinv - n) ∧
    (r <= 4 * c * k0 ^ 2 * W_adv ^ 2 ∧
      (k0 = 1 → r <= 4 * c * W_adv ^ 2)) := by
  have hext := H1 rm k n c1 s1 c2 s2 dinv h1 h2 h3
  have hH2 := (H2 r c K W_adv C_ext W_tot hFloor hTot).2 hCext
  have hH3 := H3 r c k0 K W_adv hK hH2
  exact ⟨hext, hH3⟩

end R1144
end ECDLP
