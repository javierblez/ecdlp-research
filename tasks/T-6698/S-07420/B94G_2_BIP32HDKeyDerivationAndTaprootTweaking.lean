import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B94G_2

def privPath {F : Type*} [CommRing F] : ℕ → F → (ℕ → F) → F
  | 0, k0, _ => k0
  | d + 1, k0, il => privPath d k0 il + il d

def pubPath {F Gp : Type*} [AddCommGroup Gp] (smul : F → Gp → Gp) :
    ℕ → Gp → (ℕ → F) → Gp → Gp
  | 0, K0, _, _ => K0
  | d + 1, K0, il, G => pubPath smul d K0 il G + smul (il d) G

/-- `BIP-32` Hierarchical Deterministic (`HD`) Key Derivation & `BIP-341` `MuSig2-Taproot` Key-Tweaking Theorem
    (Wuille, BIP-32 / BIP-341). -/
theorem bip32_hd_key_derivation_and_taproot_tweaking
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (d : ℕ) (k0 : F) (il : ℕ → F) (G : Gp),
      privPath d k0 il = k0 + ∑ j ∈ Finset.range d, il j ∧
      pubPath smul d (smul k0 G) il G = smul (privPath d k0 il) G ∧
      privPath d k0 il - (∑ j ∈ Finset.range d, il j) = k0) ∧
    (∀ (m : ℕ) (t_tap c : F) (a d_s k_n : ℕ → F) (G : Gp),
      let P_int := ∑ i ∈ Finset.range m, smul (a i) (smul (d_s i) G)
      let Q_tap := P_int + smul t_tap G
      let R_agg := ∑ i ∈ Finset.range m, smul (k_n i) G
      let s_tap := (∑ i ∈ Finset.range m, (k_n i + c * a i * d_s i)) + c * t_tap
      smul s_tap G = R_agg + smul c Q_tap) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (f i) P) = smul (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  constructor
  · intro d k0 il G
    have hpub : pubPath smul d (smul k0 G) il G = smul (privPath d k0 il) G := by
      induction d with
      | zero => rfl
      | succ n ih =>
        dsimp only [pubPath, privPath]
        rw [ih, ← haddL]
    have hpriv : privPath d k0 il = k0 + ∑ j ∈ Finset.range d, il j := by
      clear hpub
      induction d with
      | zero => simp [privPath]
      | succ n ih =>
        dsimp only [privPath]
        rw [ih, Finset.sum_range_succ]; ring
    exact ⟨hpriv, hpub, by rw [hpriv]; ring⟩
  · intro m t_tap c a d_s k_n G P_int Q_tap R_agg s_tap
    have hP : P_int = smul (∑ i ∈ Finset.range m, a i * d_s i) G := by
      dsimp only [P_int]
      rw [← hsumL]
      refine Finset.sum_congr rfl fun i _ => (hmul (a i) (d_s i) G).symm
    have hR : R_agg = smul (∑ i ∈ Finset.range m, k_n i) G := hsumL m k_n G
    have hQ : Q_tap = smul ((∑ i ∈ Finset.range m, a i * d_s i) + t_tap) G := by
      dsimp only [Q_tap]; rw [hP, ← haddL]
    have hs : s_tap = (∑ i ∈ Finset.range m, k_n i) + c * ((∑ i ∈ Finset.range m, a i * d_s i) + t_tap) := by
      dsimp only [s_tap]
      rw [Finset.sum_add_distrib]
      have hcad : (∑ i ∈ Finset.range m, c * a i * d_s i) = c * ∑ i ∈ Finset.range m, a i * d_s i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcad]; ring
    rw [hs, hR, hQ, haddL, hmul]

end B94G_2
