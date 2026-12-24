import Mathlib

/-!
# T-7972 companion: Chaum-Pedersen DLEQ special soundness, HVZK, and challenge uniqueness

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
Chaum-Pedersen DLEQ proofs on a prime-order group:

1. `dleq_special_soundness` / `dleq_witness_extract`: two accepting transcripts
   with the same first message and challenge difference invertible modulo `r`
   yield explicit witnesses `r ∣ (dG - (s1 - s2) * uInv)` and
   `r ∣ (dH - (s1 - s2) * uInv)`.
2. `dleq_hvzk_simulator`: given statement transcripts and challenge `c` and
   response `s`, the HVZK simulator sets `R_G = sG - cX`, `R_H = sH - cY`,
   making `(R_G, R_H, c, s)` accepting.
3. `dleq_false_statement_unique_c`: a false DLEQ statement cannot have two
   accepting transcripts with the same first message and invertible challenge
   difference; hence the accepting challenge for a fixed first message is
   unique.  The auxiliary lemma gives the direct witness from transcripts
   without assuming a pre-existing witness.
-/

namespace DLEQ

section PrimeOrderGroup

variable {G : Type*} [AddCommGroup G]

/-- Witness extraction from two accepting DLEQ transcripts in one group
coordinate, assuming `r • X = 0` and `r | (c1 - c2) * uInv - 1`. -/
theorem dleq_transcript_witness (P0 X Rg : G) (r c1 c2 s1 s2 uInv : ℤ)
    (hu : r ∣ ((c1 - c2) * uInv - 1))
    (hR : r • X = 0)
    (h1 : s1 • P0 = Rg + c1 • X)
    (h2 : s2 • P0 = Rg + c2 • X) :
    X = ((s1 - s2) * uInv) • P0 := by
  rcases hu with ⟨m, hm⟩
  have hC : (c1 - c2) * uInv = 1 + r * m := by linear_combination hm
  have hsub : (s1 - s2) • P0 = (c1 - c2) • X := by
    calc
      (s1 - s2) • P0 = s1 • P0 - s2 • P0 := by rw [sub_smul]
      _ = (Rg + c1 • X) - (Rg + c2 • X) := by rw [h1, h2]
      _ = (c1 - c2) • X := by
        rw [sub_smul]
        abel
  have hupper := congrArg (fun Y : G => uInv • Y) hsub
  simp only [smul_smul] at hupper
  have hmul : uInv * (c1 - c2) = (c1 - c2) * uInv := by ring
  rw [hmul, hC] at hupper
  have hx : ((1 + r * m) • X) = X := by
    rw [add_smul, one_smul, mul_comm r m, mul_smul, hR, smul_zero, add_zero]
  rw [hx] at hupper
  have hmul2 : uInv * (s1 - s2) = (s1 - s2) * uInv := by ring
  rw [hmul2] at hupper
  exact hupper.symm

/-- One-coordinate special soundness witness congruence: if `P` has exact
order `r`, `X = dG • P`, and two accepting transcripts with invertible
challenge difference are given, then `r ∣ (dG - (s1 - s2) * uInv)`. -/
theorem dleq_coord_divisibility (P X R : G) (r dG c1 c2 s1 s2 uInv : ℤ)
    (hord : ∀ k : ℤ, k • P = 0 ↔ r ∣ k)
    (hX : X = dG • P)
    (h1 : s1 • P = R + c1 • X)
    (h2 : s2 • P = R + c2 • X)
    (hu : r ∣ ((c1 - c2) * uInv - 1)) :
    r ∣ (dG - (s1 - s2) * uInv) := by
  rcases hu with ⟨m, hm⟩
  have hC : (c1 - c2) * uInv = 1 + r * m := by linear_combination hm
  have hsub : (s1 - s2) • P = (c1 - c2) • X := by
    calc
      (s1 - s2) • P = s1 • P - s2 • P := by rw [sub_smul]
      _ = (R + c1 • X) - (R + c2 • X) := by rw [h1, h2]
      _ = (c1 - c2) • X := by
        rw [sub_smul]
        abel
  have hzero : ((s1 - s2) - (c1 - c2) * dG) • P = 0 := by
    rw [sub_smul, hsub, hX, smul_smul, sub_self]
  have hdiv := (hord ((s1 - s2) - (c1 - c2) * dG)).mp hzero
  rcases hdiv with ⟨q, hq⟩
  refine ⟨-dG * m - q * uInv, ?_⟩
  have hA : (s1 - s2) = (c1 - c2) * dG + r * q := by linear_combination hq
  rw [hA]
  calc
    dG - ((c1 - c2) * dG + r * q) * uInv
        = dG * (1 - (c1 - c2) * uInv) - r * q * uInv := by ring
    _ = dG * (-(r * m)) - r * q * uInv := by
      rw [hC]
      ring
    _ = r * (-dG * m - q * uInv) := by ring

/-- **DLEQ special soundness / explicit witness extraction**: from two
accepting transcripts with the same first messages and a challenge difference
whose inverse `uInv` satisfies `r | ((c1 - c2) * uInv - 1)`, both coordinate
witnesses satisfy the exact congruences
`r | (dG - (s1 - s2) * uInv)` and `r | (dH - (s1 - s2) * uInv)`. -/
theorem dleq_special_soundness (P0 P1 X Y Rg Rh : G)
    (r dG dH c1 c2 s1 s2 uInv : ℤ)
    (hord0 : ∀ k : ℤ, k • P0 = 0 ↔ r ∣ k)
    (hord1 : ∀ k : ℤ, k • P1 = 0 ↔ r ∣ k)
    (hX : X = dG • P0) (hY : Y = dH • P1)
    (hg1 : s1 • P0 = Rg + c1 • X) (hg2 : s2 • P0 = Rg + c2 • X)
    (hh1 : s1 • P1 = Rh + c1 • Y) (hh2 : s2 • P1 = Rh + c2 • Y)
    (hu : r ∣ ((c1 - c2) * uInv - 1)) :
    r ∣ (dG - (s1 - s2) * uInv) ∧
      r ∣ (dH - (s1 - s2) * uInv) :=
  ⟨dleq_coord_divisibility P0 X Rg r dG c1 c2 s1 s2 uInv hord0 hX hg1 hg2 hu,
    dleq_coord_divisibility P1 Y Rh r dH c1 c2 s1 s2 uInv hord1 hY hh1 hh2 hu⟩

/-- Alias exposing the witness-extraction theorem by its descriptive name. -/
theorem dleq_witness_extract (P0 P1 X Y Rg Rh : G)
    (r dG dH c1 c2 s1 s2 uInv : ℤ)
    (hord0 : ∀ k : ℤ, k • P0 = 0 ↔ r ∣ k)
    (hord1 : ∀ k : ℤ, k • P1 = 0 ↔ r ∣ k)
    (hX : X = dG • P0) (hY : Y = dH • P1)
    (hg1 : s1 • P0 = Rg + c1 • X) (hg2 : s2 • P0 = Rg + c2 • X)
    (hh1 : s1 • P1 = Rh + c1 • Y) (hh2 : s2 • P1 = Rh + c2 • Y)
    (hu : r ∣ ((c1 - c2) * uInv - 1)) :
    r ∣ (dG - (s1 - s2) * uInv) ∧
      r ∣ (dH - (s1 - s2) * uInv) :=
  dleq_special_soundness P0 P1 X Y Rg Rh r dG dH c1 c2 s1 s2 uInv
    hord0 hord1 hX hY hg1 hg2 hh1 hh2 hu

/-- **DLEQ honest-verifier zero-knowledge simulator**: for arbitrary statement
coordinates `X, Y`, challenge `c`, and response `s`, choosing
`R_G = sG - cX` and `R_H = sH - cY` produces an accepting transcript. -/
theorem dleq_hvzk_simulator (P0 P1 X Y : G) (s c : ℤ) :
    let Rg : G := s • P0 - c • X
    let Rh : G := s • P1 - c • Y
    s • P0 = Rg + c • X ∧ s • P1 = Rh + c • Y := by
  dsimp only
  constructor <;> abel

/-- **False-statement challenge uniqueness**: if two accepting transcripts
for the same first message `(Rg, Rh)` have challenge difference invertible via
`uInv` (`r | (c1 - c2) * uInv - 1`) and `r` is a positive prime, then the
statement is necessarily true with witness `(s1 - s2) * uInv`.  Consequently a
false DLEQ statement has at most one accepting challenge for a fixed first
message (`dleq_false_statement_unique_c`). -/
theorem dleq_false_statement_unique_c (P0 P1 X Y Rg Rh : G)
    (r c1 c2 s1 s2 uInv : ℤ)
    (hR0 : r • X = 0) (hR1 : r • Y = 0)
    (hg1 : s1 • P0 = Rg + c1 • X) (hg2 : s2 • P0 = Rg + c2 • X)
    (hh1 : s1 • P1 = Rh + c1 • Y) (hh2 : s2 • P1 = Rh + c2 • Y)
    (hu : r ∣ ((c1 - c2) * uInv - 1))
    (hfalse : ∀ d : ℤ, ¬ (X = d • P0 ∧ Y = d • P1)) :
    False := by
  have hX := dleq_transcript_witness P0 X Rg r c1 c2 s1 s2 uInv hu hR0 hg1 hg2
  have hY := dleq_transcript_witness P1 Y Rh r c1 c2 s1 s2 uInv hu hR1 hh1 hh2
  exact hfalse ((s1 - s2) * uInv) ⟨hX, hY⟩

end PrimeOrderGroup

end DLEQ
