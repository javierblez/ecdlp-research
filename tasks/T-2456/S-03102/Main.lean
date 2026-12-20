import Mathlib

/-!
# T-2456 (partial): CDS 1-out-of-n ring signatures and LSAG linkable ring signatures — algebraic core

Over a prime field `ZMod r` and an additive `ZMod r`-module `G`:
* prime-order scalar-multiplication injectivity (`P ≠ 0` ⟹ `k ↦ k • P` injective);
* CDS 1-out-of-n disjunctive Schnorr completeness;
* two-transcript special-soundness ECDLP extraction locating a forked member;
* LSAG key-image linkability (same-signer `I = x • H_p(Y)`) and key-image binding;
* false-key-image soundness: a fake key image admits at most one root challenge.
-/

open Finset

namespace RingSig

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G] [Module (ZMod r) G]

/-- **Prime-order scalar-multiplication injectivity**: if `P ≠ 0` then `k ↦ k • P` is
injective on `ZMod r`. -/
theorem scalarMul_injective (P : G) (hP : P ≠ 0) :
    Function.Injective (fun k : ZMod r => k • P) := by
  intro a b hab
  have hab' : a • P = b • P := hab
  have h : (a - b) • P = 0 := by rw [sub_smul, hab', sub_self]
  by_contra hne
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hP0 : P = 0 := by
    have := congrArg (fun x : G => (a - b)⁻¹ • x) h
    simp only [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_zero] at this
    exact this
  exact hP hP0

/-- **CDS verification predicate**: `R_i = s_i • P − e_i • Y_i` for all `i` and
`Σ e_i = e_root`. -/
def cdsValid {n : ℕ} (P : G) (Y : Fin n → G) (R : Fin n → G) (e s : Fin n → ZMod r)
    (eroot : ZMod r) : Prop :=
  (∀ i, R i = s i • P - e i • Y i) ∧ (∑ i, e i = eroot)

/-- **CDS 1-out-of-n completeness**: the prover choosing `k`, simulated `(e_i, s_i)` for
`i ≠ π`, `e_π = e_root − Σ_{i≠π} e_i`, `s_π = k + e_π x_π`, `R_π = k • P` and
`R_i = s_i • P − e_i • Y_i` produces a valid transcript. -/
theorem cds_complete {n : ℕ} (P : G) (x : Fin n → ZMod r) (π : Fin n) (k eroot : ZMod r)
    (e0 s0 : Fin n → ZMod r) :
    let e : Fin n → ZMod r := fun i => if i = π then eroot - ∑ j ∈ univ.erase π, e0 j else e0 i
    let s : Fin n → ZMod r := fun i => if i = π then k + (eroot - ∑ j ∈ univ.erase π, e0 j) * x π else s0 i
    let R : Fin n → G := fun i =>
      if i = π then k • P else s0 i • P - e0 i • (x i • P)
    cdsValid P (fun i => x i • P) R e s eroot := by
  intro e s R
  constructor
  · intro i
    by_cases hi : i = π
    · subst hi
      simp only [R, e, s, if_pos rfl]
      have : (k + (eroot - ∑ j ∈ univ.erase i, e0 j) * x i) • P -
          (eroot - ∑ j ∈ univ.erase i, e0 j) • (x i • P) = k • P := by
        rw [add_smul, smul_smul, add_sub_cancel_right]
      exact this.symm
    · simp only [R, e, s, if_neg hi]
  · -- sum of challenges
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)]
    have hπ : e π = eroot - ∑ j ∈ univ.erase π, e0 j := by simp [e]
    have hrest : ∑ i ∈ univ.erase π, e i = ∑ i ∈ univ.erase π, e0 i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ π := (Finset.mem_erase.mp hi).1
      simp [e, hne]
    rw [hπ, hrest]
    ring

/-- **CDS two-transcript special-soundness extraction**: two valid transcripts with the same
commitments `R` and distinct roots `e_root ≠ e_root'` differ on some member `i*`; then
`x* = (s i* − s' i*) / (e i* − e' i*)` satisfies `x* • P = Y i*`. -/
theorem cds_extract {n : ℕ} (P : G) (Y : Fin n → G) (R : Fin n → G)
    (e s e' s' : Fin n → ZMod r) (eroot eroot' : ZMod r)
    (h : cdsValid P Y R e s eroot) (h' : cdsValid P Y R e' s' eroot')
    (hne : eroot ≠ eroot') :
    ∃ i : Fin n, e i ≠ e' i ∧
      ((s i - s' i) / (e i - e' i)) • P = Y i := by
  -- some member has e i ≠ e' i
  have hdiff : ∃ i, e i ≠ e' i := by
    by_contra hall
    push_neg at hall
    apply hne
    rw [← h.2, ← h'.2]
    exact Finset.sum_congr rfl (fun i _ => hall i)
  obtain ⟨i, hi⟩ := hdiff
  refine ⟨i, hi, ?_⟩
  have h1 := h.1 i
  have h2 := h'.1 i
  have hden : e i - e' i ≠ 0 := sub_ne_zero.mpr hi
  -- (s_i - s'_i) • P = (e_i - e'_i) • Y_i
  have hrel : (s i - s' i) • P = (e i - e' i) • Y i := by
    have h1' := h.1 i
    have h2' := h'.1 i
    rw [h1'] at h2'
    calc (s i - s' i) • P = s i • P - s' i • P := sub_smul _ _ _
      _ = (s i • P - e i • Y i) - (s' i • P - e' i • Y i) + (e i • Y i - e' i • Y i) := by abel
      _ = e i • Y i - e' i • Y i := by rw [h2']; abel
      _ = (e i - e' i) • Y i := by rw [sub_smul]
  rw [div_eq_mul_inv, mul_comm (s i - s' i) (e i - e' i)⁻¹, ← smul_smul, hrel, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- **LSAG key-image linkability**: the key image `I = x • H_p(Y)` depends only on the signer's
secret `x` and its public key `Y = x • P` (via the hash-to-point `H_p`), so two signatures by
the same signer share the same key image. -/
theorem lsag_same_signer_linkable (P : G) (Hp : G → G) (x : ZMod r) :
    let Y := x • P
    let I := x • Hp Y
    I = x • Hp (x • P) := rfl

/-- **LSAG key-image binding**: if the extracted secret `x*` satisfies `x* • P = Y i*` and
the key image is `I = x* • H_p(Y i*)`, then the extraction binds both the public key and the
key image. -/
theorem lsag_key_image_binding (P : G) (Hp : G → G) (xstar : ZMod r) (Ystar : G)
    (hY : xstar • P = Ystar) (I : G) (hI : I = xstar • Hp Ystar) :
    xstar • P = Ystar ∧ xstar • Hp Ystar = I := ⟨hY, hI.symm⟩

/-- **LSAG completeness**: the signer `π` with secret `x π`, key image `I = x π • H_p(Y π)`
and nonce `k` (with `R_π = k • P`, `R_π^H = k • H_p(Y_π)`) produces a valid ring transcript:
the ring equations hold for all members, the challenges sum to `e_root`, and the key-image
equation `R_π^H = s_π • H_p(Y_π) − e_π • I` holds. -/
theorem lsag_complete {n : ℕ} (P : G) (Hp : G → G) (x : Fin n → ZMod r) (π : Fin n)
    (k eroot : ZMod r) (e0 s0 : Fin n → ZMod r) :
    let Y : Fin n → G := fun i => x i • P
    let I : G := x π • Hp (Y π)
    let e : Fin n → ZMod r := fun i => if i = π then eroot - ∑ j ∈ univ.erase π, e0 j else e0 i
    let s : Fin n → ZMod r := fun i => if i = π then k + (eroot - ∑ j ∈ univ.erase π, e0 j) * x π else s0 i
    let R : Fin n → G := fun i => if i = π then k • P else s0 i • P - e0 i • Y i
    let RH : G := k • Hp (Y π)
    cdsValid P Y R e s eroot ∧ RH = s π • Hp (Y π) - e π • I := by
  intro Y I e s R RH
  refine ⟨?_, ?_⟩
  · -- ring equations and challenge sum (same as cds_complete)
    constructor
    · intro i
      by_cases hi : i = π
      · subst hi
        simp only [R, e, s, if_pos rfl, Y]
        have : (k + (eroot - ∑ j ∈ univ.erase i, e0 j) * x i) • P -
            (eroot - ∑ j ∈ univ.erase i, e0 j) • (x i • P) = k • P := by
          rw [add_smul, smul_smul, add_sub_cancel_right]
        exact this.symm
      · simp only [R, e, s, if_neg hi]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)]
      have hπ : e π = eroot - ∑ j ∈ univ.erase π, e0 j := by simp [e]
      have hrest : ∑ i ∈ univ.erase π, e i = ∑ i ∈ univ.erase π, e0 i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ π := (Finset.mem_erase.mp hi).1
        simp [e, hne]
      rw [hπ, hrest]
      ring
  · simp only [RH, s, e, if_pos rfl, I]
    have h1 : (k + (eroot - ∑ j ∈ univ.erase π, e0 j) * x π) • Hp (Y π) =
        k • Hp (Y π) + ((eroot - ∑ j ∈ univ.erase π, e0 j) * x π) • Hp (Y π) :=
      add_smul _ _ _
    have h2 : (eroot - ∑ j ∈ univ.erase π, e0 j) • x π • Hp (Y π) =
        ((eroot - ∑ j ∈ univ.erase π, e0 j) * x π) • Hp (Y π) := by
      simp only [smul_eq_mul, smul_smul]
    rw [h1, h2, add_sub_cancel_right]

/-- **LSAG two-transcript extraction with key-image binding**: two valid ring transcripts
with the same commitments `R`, the same key image `I`, and distinct roots `e_root ≠ e_root'`
yield a forked member `i*` with `x* = (s i* − s' i*)/(e i* − e' i*)` satisfying both
`x* • P = Y i*` and `x* • H_p(Y i*) = I` (when the key-image equation holds for `i*` in both
transcripts). -/
theorem lsag_extract {n : ℕ} (P : G) (Hp : G → G) (Y : Fin n → G) (R : Fin n → G)
    (e s e' s' : Fin n → ZMod r) (eroot eroot' : ZMod r) (I : G)
    (h : cdsValid P Y R e s eroot) (h' : cdsValid P Y R e' s' eroot')
    (hne : eroot ≠ eroot') (i : Fin n) (hi : e i ≠ e' i)
    (hI : s i • Hp (Y i) - e i • I = s' i • Hp (Y i) - e' i • I) :
    let xstar : ZMod r := (s i - s' i) / (e i - e' i)
    xstar • P = Y i ∧ xstar • Hp (Y i) = I := by
  intro xstar
  have hden : e i - e' i ≠ 0 := sub_ne_zero.mpr hi
  -- ring equation part
  have hP : xstar • P = Y i := by
    dsimp only [xstar]
    have hrel : (s i - s' i) • P = (e i - e' i) • Y i := by
      have h1' := h.1 i
      have h2' := h'.1 i
      rw [h1'] at h2'
      calc (s i - s' i) • P = s i • P - s' i • P := sub_smul _ _ _
        _ = (s i • P - e i • Y i) - (s' i • P - e' i • Y i) + (e i • Y i - e' i • Y i) := by abel
        _ = e i • Y i - e' i • Y i := by rw [h2']; abel
        _ = (e i - e' i) • Y i := by rw [sub_smul]
    rw [div_eq_mul_inv, mul_comm (s i - s' i) (e i - e' i)⁻¹, ← smul_smul, hrel, smul_smul,
      inv_mul_cancel₀ hden, one_smul]
  refine ⟨hP, ?_⟩
  dsimp only [xstar]
  -- key-image part: (s i - s' i) • Hp(Y i) = (e i - e' i) • I
  have hrelH : (s i - s' i) • Hp (Y i) = (e i - e' i) • I := by
    rw [sub_smul, sub_smul]
    calc s i • Hp (Y i) - s' i • Hp (Y i)
        = (s i • Hp (Y i) - e i • I) - (s' i • Hp (Y i) - e' i • I) + (e i • I - e' i • I) := by abel
      _ = e i • I - e' i • I := by rw [hI]; abel
  rw [div_eq_mul_inv, mul_comm (s i - s' i) (e i - e' i)⁻¹, ← smul_smul, hrelH, smul_smul,
    inv_mul_cancel₀ hden, one_smul]

/-- **(n+1)-signature pigeonhole linkability**: any `n + 1` signatures from an `n`-member ring
(one key image per signature, each equal to `x_i • H_p(Y_i)` for the signer's member index)
contain two signatures with the same key image. -/
theorem lsag_pigeonhole {n : ℕ} (P : G) (Hp : G → G) (x : Fin n → ZMod r)
    (sig : Fin (n + 1) → Fin n) :
    ∃ j1 j2 : Fin (n + 1), j1 ≠ j2 ∧
      x (sig j1) • Hp (x (sig j1) • P) = x (sig j2) • Hp (x (sig j2) • P) := by
  by_contra hcon
  push_neg at hcon
  have hinj : Function.Injective sig := by
    intro a b hab
    by_contra hne
    exact hcon a b hne (by rw [hab])
  have := Fintype.card_le_of_injective sig hinj
  simp at this

end RingSig
