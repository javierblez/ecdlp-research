import Mathlib

/-!
SnarkPack / BMMTV TIPP halving and recursive collapse.
The target group is written additively, and `•` is the scalar action.
-/

open scoped BigOperators

variable {F G1 G2 GT : Type*}
variable [CommRing F]
variable [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable [Module F G1] [Module F G2] [Module F GT]

/-- Left half of a length-`2m` vector. -/
def leftHalf {α : Type*} {m : ℕ} (v : Fin (2 * m) → α) : Fin m → α :=
  fun j => v ⟨j.1, by omega⟩

/-- Right half of a length-`2m` vector. -/
def rightHalf {α : Type*} {m : ℕ} (v : Fin (2 * m) → α) : Fin m → α :=
  fun j => v ⟨m + j.1, by omega⟩

/-- One TIPP halving of the first vector. -/
def halveA {m : ℕ} (x : F) (A : Fin (2 * m) → G1) : Fin m → G1 :=
  fun j => leftHalf A j + x • rightHalf A j

/-- One TIPP halving of the second vector. -/
def halveB {m : ℕ} (xi : F) (B : Fin (2 * m) → G2) : Fin m → G2 :=
  fun j => leftHalf B j + xi • rightHalf B j

/-- Pairing inner product. -/
def pairSum (e : G1 → G2 → GT) {n : ℕ} (A : Fin n → G1) (B : Fin n → G2) : GT :=
  ∑ i, e (A i) (B i)

/-- Left cross term `Z_L`. -/
def crossL (e : G1 → G2 → GT) {m : ℕ} (A : Fin (2 * m) → G1) (B : Fin (2 * m) → G2) : GT :=
  ∑ j, e (rightHalf A j) (leftHalf B j)

/-- Right cross term `Z_R`. -/
def crossR (e : G1 → G2 → GT) {m : ℕ} (A : Fin (2 * m) → G1) (B : Fin (2 * m) → G2) : GT :=
  ∑ j, e (leftHalf A j) (rightHalf B j)

lemma pair_expand
    (e : G1 → G2 → GT)
    (heL : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q + e P2 Q)
    (heR : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 + e P Q2)
    (hsL : ∀ (c : F) P Q, e (c • P) Q = c • e P Q)
    (hsR : ∀ (c : F) P Q, e P (c • Q) = c • e P Q)
    (x xi : F) (A A' : G1) (B B' : G2) :
    e (A + x • A') (B + xi • B') =
      e A B + xi • e A B' + x • e A' B + (x * xi) • e A' B' := by
  rw [heL, heR, heR, hsL, hsR, hsR, hsL, smul_smul, mul_comm xi x]
  abel

lemma pair_halve_point
    (e : G1 → G2 → GT)
    (heL : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q + e P2 Q)
    (heR : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 + e P Q2)
    (hsL : ∀ (c : F) P Q, e (c • P) Q = c • e P Q)
    (hsR : ∀ (c : F) P Q, e P (c • Q) = c • e P Q)
    (x xi : F) (hx : x * xi = 1) (A A' : G1) (B B' : G2) :
    e (A + x • A') (B + xi • B') =
      e A B + e A' B' + x • e A' B + xi • e A B' := by
  rw [pair_expand e heL heR hsL hsR, hx, one_smul]
  abel

lemma pairSum_split (e : G1 → G2 → GT) {m : ℕ}
    (A : Fin (2 * m) → G1) (B : Fin (2 * m) → G2) :
    pairSum e A B = pairSum e (leftHalf A) (leftHalf B) + pairSum e (rightHalf A) (rightHalf B) := by
  unfold pairSum leftHalf rightHalf
  have hlen : 2 * m = m + m := by omega
  let eFin : Fin (m + m) ≃ Fin (2 * m) := finCongr hlen.symm
  have hsum :
      ∑ i : Fin (2 * m), e (A i) (B i) =
        ∑ i : Fin (m + m), e (A (eFin i)) (B (eFin i)) := by
    exact (Fintype.sum_equiv eFin _ _ (fun i => rfl)).symm
  rw [hsum, Fin.sum_univ_add]
  rfl

theorem tipp_halving
    (e : G1 → G2 → GT)
    (heL : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q + e P2 Q)
    (heR : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 + e P Q2)
    (hsL : ∀ (c : F) P Q, e (c • P) Q = c • e P Q)
    (hsR : ∀ (c : F) P Q, e P (c • Q) = c • e P Q)
    {m : ℕ} (x xi : F) (hx : x * xi = 1)
    (A : Fin (2 * m) → G1) (B : Fin (2 * m) → G2) :
    pairSum e (halveA x A) (halveB xi B) =
      x • crossL e A B + pairSum e A B + xi • crossR e A B := by
  have hterm : ∀ j : Fin m,
      e (halveA x A j) (halveB xi B j) =
        e (leftHalf A j) (leftHalf B j) + e (rightHalf A j) (rightHalf B j) +
          x • e (rightHalf A j) (leftHalf B j) + xi • e (leftHalf A j) (rightHalf B j) := by
    intro j
    simpa [halveA, halveB] using
      pair_halve_point e heL heR hsL hsR x xi hx
        (leftHalf A j) (rightHalf A j) (leftHalf B j) (rightHalf B j)
  unfold pairSum crossL crossR
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  have hsplit := pairSum_split e A B
  unfold pairSum at hsplit
  rw [hsplit]
  abel


lemma two_pow_succ (d : ℕ) : 2 ^ (d + 1) = 2 * 2 ^ d := by
  simp [pow_succ, mul_comm]

/-- Cast a vector along an equality of lengths. -/
def castVec {α : Type*} {n m : ℕ} (h : n = m) (v : Fin n → α) : Fin m → α :=
  fun i => v (Fin.cast h.symm i)

lemma pairSum_cast (e : G1 → G2 → GT) {n m : ℕ} (h : n = m)
    (A : Fin n → G1) (B : Fin n → G2) :
    pairSum e (castVec h A) (castVec h B) = pairSum e A B := by
  unfold pairSum castVec
  exact Fintype.sum_equiv (finCongr h.symm) _ _ (fun i => by simp)

/-- Final first coordinate after `d` TIPP rounds. -/
def tippAfin : (d : ℕ) → (Fin d → F) → (Fin (2 ^ d) → G1) → G1
  | 0, _, A => A ⟨0, by simp⟩
  | d + 1, x, A =>
      tippAfin d (fun r => x r.succ)
        (halveA (x 0) (castVec (two_pow_succ d) A))

/-- Final second coordinate after `d` TIPP rounds. -/
def tippBfin : (d : ℕ) → (Fin d → F) → (Fin (2 ^ d) → G2) → G2
  | 0, _, B => B ⟨0, by simp⟩
  | d + 1, xi, B =>
      tippBfin d (fun r => xi r.succ)
        (halveB (xi 0) (castVec (two_pow_succ d) B))

/-- Left cross term of round `r`. -/
def tippZL (e : G1 → G2 → GT) :
    (d : ℕ) → (Fin d → F) → (Fin d → F) → (Fin (2 ^ d) → G1) → (Fin (2 ^ d) → G2) → Fin d → GT
  | 0, _, _, _, _, r => nomatch r
  | d + 1, x, xi, A, B, r =>
      Fin.cases
        (crossL e (castVec (two_pow_succ d) A) (castVec (two_pow_succ d) B))
        (fun r' =>
          tippZL e d (fun s => x s.succ) (fun s => xi s.succ)
            (halveA (x 0) (castVec (two_pow_succ d) A))
            (halveB (xi 0) (castVec (two_pow_succ d) B))
            r')
        r

/-- Right cross term of round `r`. -/
def tippZR (e : G1 → G2 → GT) :
    (d : ℕ) → (Fin d → F) → (Fin d → F) → (Fin (2 ^ d) → G1) → (Fin (2 ^ d) → G2) → Fin d → GT
  | 0, _, _, _, _, r => nomatch r
  | d + 1, x, xi, A, B, r =>
      Fin.cases
        (crossR e (castVec (two_pow_succ d) A) (castVec (two_pow_succ d) B))
        (fun r' =>
          tippZR e d (fun s => x s.succ) (fun s => xi s.succ)
            (halveA (x 0) (castVec (two_pow_succ d) A))
            (halveB (xi 0) (castVec (two_pow_succ d) B))
            r')
        r

lemma pairSum_one (e : G1 → G2 → GT) (A : Fin 1 → G1) (B : Fin 1 → G2) :
    pairSum e A B = e (A ⟨0, by decide⟩) (B ⟨0, by decide⟩) := by
  simp [pairSum]

theorem tipp_collapse
    (e : G1 → G2 → GT)
    (heL : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q + e P2 Q)
    (heR : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 + e P Q2)
    (hsL : ∀ (c : F) P Q, e (c • P) Q = c • e P Q)
    (hsR : ∀ (c : F) P Q, e P (c • Q) = c • e P Q)
    (d : ℕ) (x xi : Fin d → F) (hinv : ∀ r, x r * xi r = 1)
    (A : Fin (2 ^ d) → G1) (B : Fin (2 ^ d) → G2) :
    pairSum e A B =
      e (tippAfin d x A) (tippBfin d xi B) -
        ∑ r : Fin d, (x r • tippZL e d x xi A B r + xi r • tippZR e d x xi A B r) := by
  induction d with
  | zero =>
    simp [tippAfin, tippBfin, pairSum_one]
  | succ d ih =>
    let hlen : 2 ^ (d + 1) = 2 * 2 ^ d := two_pow_succ d
    let hhalf : 2 ^ d = 2 ^ d := rfl
    let A0 := castVec hlen A
    let B0 := castVec hlen B
    let A1 := halveA (x 0) A0
    let B1 := halveB (xi 0) B0
    let hpow : 2 ^ d = 2 ^ d := rfl
    let A1' := A1
    let B1' := B1
    have hsum : pairSum e A B = pairSum e A0 B0 := (pairSum_cast e hlen A B).symm
    have hhalfstep := tipp_halving e heL heR hsL hsR (x 0) (xi 0) (hinv 0) A0 B0
    have hcast : pairSum e A1' B1' = pairSum e A1 B1 := rfl
    have htail := ih (fun r => x r.succ) (fun r => xi r.succ) (fun r => hinv r.succ) A1' B1'
    have hfinalA : tippAfin (d + 1) x A = tippAfin d (fun r => x r.succ) A1' := by
      rfl
    have hfinalB : tippBfin (d + 1) xi B = tippBfin d (fun r => xi r.succ) B1' := by
      rfl
    have hZL0 : tippZL e (d + 1) x xi A B 0 = crossL e A0 B0 := by
      rfl
    have hZR0 : tippZR e (d + 1) x xi A B 0 = crossR e A0 B0 := by
      rfl
    have hZLs : ∀ r : Fin d,
        tippZL e (d + 1) x xi A B r.succ =
          tippZL e d (fun s => x s.succ) (fun s => xi s.succ) A1' B1' r := by
      intro r
      rfl
    have hZRs : ∀ r : Fin d,
        tippZR e (d + 1) x xi A B r.succ = tippZR e d (fun s => x s.succ) (fun s => xi s.succ) A1' B1' r := by
      intro r
      rfl
    have hsumcross :
        ∑ r : Fin (d + 1), (x r • tippZL e (d + 1) x xi A B r + xi r • tippZR e (d + 1) x xi A B r) =
          (x 0 • crossL e A0 B0 + xi 0 • crossR e A0 B0) +
            ∑ r : Fin d, (x r.succ • tippZL e d (fun s => x s.succ) (fun s => xi s.succ) A1' B1' r +
              xi r.succ • tippZR e d (fun s => x s.succ) (fun s => xi s.succ) A1' B1' r) := by
      rw [Fin.sum_univ_succ]
      simp [hZL0, hZR0, hZLs, hZRs]
    rw [hsum, hsumcross, hfinalA, hfinalB]
    have hrearr :
        pairSum e A0 B0 =
          pairSum e A1 B1 - (x 0 • crossL e A0 B0 + xi 0 • crossR e A0 B0) := by
      rw [hhalfstep]
      abel
    rw [hrearr, ← hcast, htail]
    abel

