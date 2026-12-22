import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B75G_2

open Finset

def baseFoldEnc {F : Type*} [CommRing F] (n0 : ℕ) (enc0 : F → ℕ → F) (T : ℕ → ℕ → F) :
    ℕ → (ℕ → F) → ℕ → F
  | 0, m, j => enc0 (m 0) j
  | d + 1, m, j =>
      let half := n0 * 2 ^ d
      if j < half then
        baseFoldEnc n0 enc0 T d m j + T d j * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) j
      else
        baseFoldEnc n0 enc0 T d m (j - half) -
          T d (j - half) * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) (j - half)

def foldMsg {F : Type*} [CommRing F] (d : ℕ) (α : F) (m : ℕ → F) (i : ℕ) : F :=
  (1 - α) * m i + α * m (2 ^ d + i)

def foldCW {F : Type*} [CommRing F] (half : ℕ) (two_inv α : F) (T_inv : ℕ → F)
    (w : ℕ → F) (j : ℕ) : F :=
  (1 - α) * two_inv * (w j + w (j + half)) +
  α * two_inv * T_inv j * (w j - w (j + half))

def multiFoldMsg {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → F
  | 0, _, m => m 0
  | d + 1, α, m => multiFoldMsg d α (foldMsg d (α d) m)

def multiFoldCW {F : Type*} [CommRing F] (n0 : ℕ) (two_inv : F) :
    ℕ → (ℕ → F) → (ℕ → ℕ → F) → (ℕ → F) → ℕ → F
  | 0, _, _, w => w
  | d + 1, α, T_inv, w =>
      multiFoldCW n0 two_inv d α T_inv (foldCW (n0 * 2 ^ d) two_inv (α d) (T_inv d) w)

def mleEval {F : Type*} [CommRing F] (d : ℕ) (m α : ℕ → F) : F :=
  ∑ x ∈ Finset.range (2 ^ d),
    m x * ∏ b ∈ Finset.range d, if (x / 2 ^ b) % 2 = 0 then (1 - α b) else α b

def scClaim {F : Type*} [CommRing F] (d : ℕ) (m g : ℕ → F) : F :=
  ∑ x ∈ Finset.range (2 ^ d), m x * g x

def scRoundPoly {F : Type*} [CommRing F] (d : ℕ) (m g : ℕ → F) (X : F) : F :=
  ∑ i ∈ Finset.range (2 ^ d),
    ((1 - X) * m i + X * m (2 ^ d + i)) * ((1 - X) * g i + X * g (2 ^ d + i))

private theorem baseFoldEnc_lin {F : Type*} [CommRing F] (n0 : ℕ) (enc0 : F → ℕ → F)
    (henc0 : ∀ (a b x y : F) (j : ℕ), enc0 (a * x + b * y) j = a * enc0 x j + b * enc0 y j)
    (T : ℕ → ℕ → F) (d : ℕ) :
    ∀ (a b : F) (m1 m2 : ℕ → F) (j : ℕ),
      baseFoldEnc n0 enc0 T d (fun i => a * m1 i + b * m2 i) j =
        a * baseFoldEnc n0 enc0 T d m1 j + b * baseFoldEnc n0 enc0 T d m2 j := by
  induction d with
  | zero =>
    intro a b m1 m2 j
    exact henc0 a b (m1 0) (m2 0) j
  | succ d ih =>
    intro a b m1 m2 j
    unfold baseFoldEnc
    dsimp only
    split_ifs
    · rw [ih a b m1 m2 j, ih a b (fun i => m1 (2 ^ d + i)) (fun i => m2 (2 ^ d + i)) j]; ring
    · rw [ih a b m1 m2 (j - n0 * 2 ^ d),
          ih a b (fun i => m1 (2 ^ d + i)) (fun i => m2 (2 ^ d + i)) (j - n0 * 2 ^ d)]; ring

private theorem foldCW_comm {F : Type*} [CommRing F] (n0 : ℕ) (enc0 : F → ℕ → F)
    (henc0 : ∀ (a b x y : F) (j : ℕ), enc0 (a * x + b * y) j = a * enc0 x j + b * enc0 y j)
    (T : ℕ → ℕ → F) (two_inv : F) (h2 : 2 * two_inv = 1)
    (d : ℕ) (α : F) (T_inv : ℕ → F) (hT : ∀ j < n0 * 2 ^ d, T d j * T_inv j = 1)
    (m : ℕ → F) (j : ℕ) (hj : j < n0 * 2 ^ d) :
    foldCW (n0 * 2 ^ d) two_inv α T_inv (baseFoldEnc n0 enc0 T (d + 1) m) j =
      baseFoldEnc n0 enc0 T d (foldMsg d α m) j := by
  unfold foldCW
  have hL : baseFoldEnc n0 enc0 T (d + 1) m j =
      baseFoldEnc n0 enc0 T d m j + T d j * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) j := by
    change (if j < n0 * 2 ^ d then
      baseFoldEnc n0 enc0 T d m j + T d j * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) j
      else baseFoldEnc n0 enc0 T d m (j - n0 * 2 ^ d) -
        T d (j - n0 * 2 ^ d) * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) (j - n0 * 2 ^ d)) = _
    rw [if_pos hj]
  have hR : baseFoldEnc n0 enc0 T (d + 1) m (j + n0 * 2 ^ d) =
      baseFoldEnc n0 enc0 T d m j - T d j * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) j := by
    change (if j + n0 * 2 ^ d < n0 * 2 ^ d then
      baseFoldEnc n0 enc0 T d m (j + n0 * 2 ^ d) + T d (j + n0 * 2 ^ d) * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) (j + n0 * 2 ^ d)
      else baseFoldEnc n0 enc0 T d m (j + n0 * 2 ^ d - n0 * 2 ^ d) -
        T d (j + n0 * 2 ^ d - n0 * 2 ^ d) * baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) (j + n0 * 2 ^ d - n0 * 2 ^ d)) = _
    have hnot : ¬ (j + n0 * 2 ^ d < n0 * 2 ^ d) := by omega
    rw [if_neg hnot, Nat.add_sub_cancel]
  rw [hL, hR]
  have hlin := baseFoldEnc_lin n0 enc0 henc0 T d (1 - α) α m (fun i => m (2 ^ d + i)) j
  have hfm : (fun i => (1 - α) * m i + α * m (2 ^ d + i)) = foldMsg d α m := rfl
  rw [hfm] at hlin
  rw [hlin]
  set E1 := baseFoldEnc n0 enc0 T d m j
  set E2 := baseFoldEnc n0 enc0 T d (fun i => m (2 ^ d + i)) j
  calc (1 - α) * two_inv * (E1 + T d j * E2 + (E1 - T d j * E2)) +
        α * two_inv * T_inv j * (E1 + T d j * E2 - (E1 - T d j * E2))
      = (1 - α) * (2 * two_inv) * E1 + α * (2 * two_inv) * (T d j * T_inv j) * E2 := by ring
    _ = (1 - α) * E1 + α * E2 := by rw [h2, hT j hj]; ring

private theorem multiFoldMsg_eq_mle {F : Type*} [CommRing F] (d : ℕ) :
    ∀ (α m : ℕ → F), multiFoldMsg d α m = mleEval d m α := by
  induction d with
  | zero =>
    intro α m; unfold multiFoldMsg mleEval; simp
  | succ d ih =>
    intro α m
    change multiFoldMsg d α (foldMsg d (α d) m) = mleEval (d + 1) m α
    rw [ih α (foldMsg d (α d) m)]
    unfold mleEval foldMsg
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [h2, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i < 2 ^ d := Finset.mem_range.mp hi
    have hprodL :
        (∏ b ∈ Finset.range (d + 1), if (i / 2 ^ b) % 2 = 0 then (1 - α b) else α b) =
          (∏ b ∈ Finset.range d, if (i / 2 ^ b) % 2 = 0 then (1 - α b) else α b) * (1 - α d) := by
      rw [Finset.prod_range_succ, Nat.div_eq_of_lt hil]; simp
    have hprodR :
        (∏ b ∈ Finset.range (d + 1), if ((2 ^ d + i) / 2 ^ b) % 2 = 0 then (1 - α b) else α b) =
          (∏ b ∈ Finset.range d, if (i / 2 ^ b) % 2 = 0 then (1 - α b) else α b) * α d := by
      rw [Finset.prod_range_succ]
      have htop : (2 ^ d + i) / 2 ^ d = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [htop]; simp only [Nat.one_mod, OfNat.one_ne_ofNat, ite_false]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      have hbd : b < d := Finset.mem_range.mp hb
      have h2pos : 0 < 2 ^ b := Nat.pow_pos (by omega)
      have hpow_fac : 2 ^ d = 2 ^ b * (2 * 2 ^ (d - 1 - b)) := by
        have hexp : d = b + (1 + (d - 1 - b)) := by omega
        calc 2 ^ d = 2 ^ (b + (1 + (d - 1 - b))) := by rw [← hexp]
          _ = 2 ^ b * (2 ^ 1 * 2 ^ (d - 1 - b)) := by rw [pow_add, pow_add]
          _ = 2 ^ b * (2 * 2 ^ (d - 1 - b)) := by ring
      have hdiv : (2 ^ d + i) / 2 ^ b = i / 2 ^ b + 2 * 2 ^ (d - 1 - b) := by
        rw [hpow_fac, add_comm, Nat.add_mul_div_left _ _ h2pos]
      rw [hdiv, Nat.add_mul_mod_self_left]
    rw [hprodL, hprodR]; ring

private theorem multiFoldCW_eq_enc0 {F : Type*} [CommRing F] (n0 : ℕ) (enc0 : F → ℕ → F)
    (henc0 : ∀ (a b x y : F) (j : ℕ), enc0 (a * x + b * y) j = a * enc0 x j + b * enc0 y j)
    (T : ℕ → ℕ → F) (two_inv : F) (h2 : 2 * two_inv = 1) (d : ℕ) :
    ∀ (α : ℕ → F) (T_inv : ℕ → ℕ → F) (m : ℕ → F),
      (∀ r < d, ∀ j < n0 * 2 ^ r, T r j * T_inv r j = 1) →
      ∀ j < n0, multiFoldCW n0 two_inv d α T_inv (baseFoldEnc n0 enc0 T d m) j =
        enc0 (mleEval d m α) j := by
  induction d with
  | zero =>
    intro α T_inv m _ j _
    unfold multiFoldCW baseFoldEnc mleEval; simp
  | succ d ih =>
    intro α T_inv m hT j hj
    change multiFoldCW n0 two_inv d α T_inv
      (foldCW (n0 * 2 ^ d) two_inv (α d) (T_inv d) (baseFoldEnc n0 enc0 T (d + 1) m)) j =
        enc0 (mleEval (d + 1) m α) j
    have hcongr : ∀ (r : ℕ) (w1 w2 : ℕ → F),
        (∀ j < n0 * 2 ^ r, w1 j = w2 j) →
        ∀ j < n0, multiFoldCW n0 two_inv r α T_inv w1 j = multiFoldCW n0 two_inv r α T_inv w2 j := by
      intro r
      induction r with
      | zero =>
        intro w1 w2 hw j hj0
        unfold multiFoldCW
        exact hw j (by simpa using hj0)
      | succ r ihr =>
        intro w1 w2 hw j hj0
        apply ihr
        intro k hk
        unfold foldCW
        have hk1 : k < n0 * 2 ^ (r + 1) := by
          have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
          rw [hpow, mul_add]; omega
        have hk2 : k + n0 * 2 ^ r < n0 * 2 ^ (r + 1) := by
          have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
          rw [hpow, mul_add]; omega
        rw [hw k hk1, hw (k + n0 * 2 ^ r) hk2]
        exact hj0
    rw [hcongr d _ (baseFoldEnc n0 enc0 T d (foldMsg d (α d) m))
          (fun k hk => foldCW_comm n0 enc0 henc0 T two_inv h2 d (α d) (T_inv d)
            (hT d (Nat.lt_succ_self d)) m k hk) j hj]
    rw [ih α T_inv (foldMsg d (α d) m) (fun r hr => hT r (Nat.lt_succ_of_lt hr)) j hj]
    rw [← multiFoldMsg_eq_mle d α (foldMsg d (α d) m), ← multiFoldMsg_eq_mle (d + 1) α m]
    rfl

/-- `BaseFold` (Zeilberger-Chen-Fisch, CRYPTO 2024) Foldable Linear Code Linearity, Single-Round
    Folding Commutation, Full `d`-Round Multilinear Collapse & Interleaved Sumcheck Consistency Theorem. -/
theorem basefold_sumcheck_iopp {F : Type*} [CommRing F]
    (n0 : ℕ) (enc0 : F → ℕ → F)
    (henc0 : ∀ (a b x y : F) (j : ℕ), enc0 (a * x + b * y) j = a * enc0 x j + b * enc0 y j)
    (T : ℕ → ℕ → F) (two_inv : F) (h2 : 2 * two_inv = 1) :
    (∀ (d : ℕ) (a b : F) (m1 m2 : ℕ → F) (j : ℕ),
      baseFoldEnc n0 enc0 T d (fun i => a * m1 i + b * m2 i) j =
        a * baseFoldEnc n0 enc0 T d m1 j + b * baseFoldEnc n0 enc0 T d m2 j) ∧
    (∀ (d : ℕ) (α : F) (T_inv : ℕ → F) (m : ℕ → F),
      (∀ j < n0 * 2 ^ d, T d j * T_inv j = 1) →
      ∀ j < n0 * 2 ^ d,
        foldCW (n0 * 2 ^ d) two_inv α T_inv (baseFoldEnc n0 enc0 T (d + 1) m) j =
          baseFoldEnc n0 enc0 T d (foldMsg d α m) j) ∧
    (∀ (d : ℕ) (α : ℕ → F) (T_inv : ℕ → ℕ → F) (m : ℕ → F),
      multiFoldMsg d α m = mleEval d m α ∧
      ((∀ r < d, ∀ j < n0 * 2 ^ r, T r j * T_inv r j = 1) →
        ∀ j < n0, multiFoldCW n0 two_inv d α T_inv (baseFoldEnc n0 enc0 T d m) j =
          enc0 (mleEval d m α) j)) ∧
    (∀ (d : ℕ) (m g : ℕ → F) (α_d : F),
      scRoundPoly d m g 0 + scRoundPoly d m g 1 = scClaim (d + 1) m g ∧
      scRoundPoly d m g α_d = scClaim d (foldMsg d α_d m) (foldMsg d α_d g)) := by
  refine ⟨fun d => baseFoldEnc_lin n0 enc0 henc0 T d,
          fun d α T_inv m hT j hj => foldCW_comm n0 enc0 henc0 T two_inv h2 d α T_inv hT m j hj,
          fun d α T_inv m => ⟨multiFoldMsg_eq_mle d α m, multiFoldCW_eq_enc0 n0 enc0 henc0 T two_inv h2 d α T_inv m⟩,
          ?_⟩
  intro d m g α_d
  constructor
  · unfold scRoundPoly scClaim
    have h2pow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [h2pow, Finset.sum_range_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold scRoundPoly scClaim foldMsg
    rfl

end B75G_2
