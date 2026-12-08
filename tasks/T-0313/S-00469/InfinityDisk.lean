import Mathlib.Algebra.Divisibility.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

namespace InfinityDisk

variable {R : Type*} [CommRing R]

/-- The equation in the chart with projective coordinate `Y = 1`. -/
def cubicUpdate (a b u v : R) : R := u ^ 3 + a * u * v ^ 2 + b * v ^ 3

private theorem update_dvd (a b : R) {t u v : R} (hu : t ∣ u) (hv : t ∣ v) :
    t ∣ cubicUpdate a b u v := by
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨V, rfl⟩ := hv
  refine ⟨t ^ 2 * (U ^ 3 + a * U * V ^ 2 + b * V ^ 3), ?_⟩
  unfold cubicUpdate
  ring

private theorem update_contract (a b : R) {t u v w : R} {n : ℕ}
    (hv : t ∣ v) (hw : t ∣ w) (h : t ^ n ∣ v - w) :
    t ^ (n + 1) ∣ cubicUpdate a b u v - cubicUpdate a b u w := by
  obtain ⟨V, hV⟩ := hv
  obtain ⟨W, hW⟩ := hw
  obtain ⟨d, hd⟩ := h
  have hfactor : cubicUpdate a b u v - cubicUpdate a b u w =
      (v - w) * (a * u * (v + w) + b * (v ^ 2 + v * w + w ^ 2)) := by
    unfold cubicUpdate
    ring
  rw [hfactor, hd]
  refine ⟨d * (a * u * (V + W) + b * t * (V ^ 2 + V * W + W ^ 2)), ?_⟩
  simp only [hV, hW, pow_succ t n]
  ring

/-- Iterating the chart equation from zero stabilizes in a ring whose chart
parameter is nilpotent. The fixed point in the disk is unique. -/
theorem existsUnique_chart_coordinate (a b : R) {t u : R} {k : ℕ}
    (ht : t ^ k = 0) (hu : t ∣ u) :
    ∃! v : R, t ∣ v ∧ v = cubicUpdate a b u v := by
  let v : ℕ → R := fun n => Nat.rec 0 (fun _ x => cubicUpdate a b u x) n
  have hzero : v 0 = 0 := rfl
  have hsucc (n : ℕ) : v (n + 1) = cubicUpdate a b u (v n) := rfl
  have hdiv (n : ℕ) : t ∣ v n := by
    induction n with
    | zero => rw [hzero]; exact dvd_zero _
    | succ n ih => rw [hsucc]; exact update_dvd a b hu ih
  have hdiff (n : ℕ) : t ^ (n + 1) ∣ v (n + 1) - v n := by
    induction n with
    | zero =>
      rw [hzero, sub_zero, show (0 + 1 : ℕ) = 1 from rfl, pow_one]
      exact hdiv 1
    | succ n ih =>
      change t ^ (n + 1 + 1) ∣ cubicUpdate a b u (v (n + 1)) - cubicUpdate a b u (v n)
      exact update_contract a b (hdiv (n + 1)) (hdiv n) ih
  have hfixed : cubicUpdate a b u (v k) = v k := by
    have h := hdiff k
    rw [pow_succ, ht, zero_mul] at h
    exact sub_eq_zero.mp (zero_dvd_iff.mp h)
  refine ⟨v k, ⟨hdiv k, hfixed.symm⟩, ?_⟩
  intro w hw
  have hdiffw (n : ℕ) : t ^ n ∣ w - v k := by
    induction n with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have h := update_contract a b (u := u) hw.1 (hdiv k) ih
      rw [← hw.2, hfixed] at h
      exact h
  have h := hdiffw k
  rw [ht, zero_dvd_iff] at h
  exact sub_eq_zero.mp h

/-- Points in the chart reducing to the origin of its two coordinates. -/
def ChartPoints (t a b : R) :=
  {uv : R × R // t ∣ uv.1 ∧ t ∣ uv.2 ∧ uv.2 = cubicUpdate a b uv.1 uv.2}

/-- Projection to `u` parametrizes the disk. -/
noncomputable def chartProjectionEquiv (a b : R) {t : R} {k : ℕ} (ht : t ^ k = 0) :
    ChartPoints t a b ≃ {u : R // t ∣ u} :=
  Equiv.ofBijective (fun x => ⟨x.val.1, x.prop.1⟩) (by
    constructor
    · rintro ⟨⟨u, v⟩, hu, hv, heq⟩ ⟨⟨u', v'⟩, _, hv', heq'⟩ h
      have hEq : u = u' := congrArg Subtype.val h
      subst u'
      obtain ⟨_, _, huniq⟩ := existsUnique_chart_coordinate a b ht hu
      exact Subtype.ext (Prod.ext rfl ((huniq _ ⟨hv, heq⟩).trans (huniq _ ⟨hv', heq'⟩).symm))
    · rintro ⟨u, hu⟩
      obtain ⟨v, ⟨hv, heq⟩, _⟩ := existsUnique_chart_coordinate a b ht hu
      exact ⟨⟨(u, v), hu, hv, heq⟩, rfl⟩)

/-- The multiples of `p` in `ZMod (p^(n+1))` have representatives `p*i`,
where `i` ranges over `Fin (p^n)`. No primality assumption is needed here. -/
noncomputable def zmod_multiples_equiv (p n : ℕ) (hp : 0 < p) :
    Fin (p ^ n) ≃ {u : ZMod (p ^ (n + 1)) // (p : ZMod (p ^ (n + 1))) ∣ u} := by
  letI : NeZero (p ^ (n + 1)) := ⟨(pow_pos hp _).ne'⟩
  have hbound (i : Fin (p ^ n)) : p * i.val < p ^ (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left i.isLt hp
  let f : Fin (p ^ n) → {u : ZMod (p ^ (n + 1)) // (p : ZMod (p ^ (n + 1))) ∣ u} :=
    fun i => ⟨(↑(p * i.val) : ZMod (p ^ (n + 1))), ⟨(i.val : ZMod (p ^ (n + 1))), Nat.cast_mul _ _⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hv := congrArg (fun x => x.val.val) h
    change (↑(p * i.val) : ZMod (p ^ (n + 1))).val = (↑(p * j.val) : ZMod (p ^ (n + 1))).val at hv
    rw [ZMod.val_natCast_of_lt (hbound i), ZMod.val_natCast_of_lt (hbound j)] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp hv)
  · rintro ⟨x, ⟨y, hy⟩⟩
    have hval : p ∣ x.val := by
      rw [hy, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (dvd_pow_self p (Nat.succ_ne_zero n))).mpr (dvd_mul_right p _)
    obtain ⟨i, hi⟩ := hval
    have hil : i < p ^ n := by
      apply (Nat.mul_lt_mul_left hp).mp
      rw [← hi, ← pow_succ']
      exact ZMod.val_lt x
    refine ⟨⟨i, hil⟩, Subtype.ext ?_⟩
    change (↑(p * i) : ZMod (p ^ (n + 1))) = x
    rw [← hi, ZMod.natCast_zmod_val]

/-- Over `ZMod (p^(n+1))` the normalized chart has exactly `p^n` lifts. -/
theorem card_zmod_chart (p n : ℕ) (hp : 0 < p) (a b : ZMod (p ^ (n + 1))) :
    Nat.card (ChartPoints (p : ZMod (p ^ (n + 1))) a b) = p ^ n := by
  have ht : (p : ZMod (p ^ (n + 1))) ^ (n + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  calc
    _ = Nat.card (Fin (p ^ n)) :=
      Nat.card_congr ((chartProjectionEquiv a b ht).trans (zmod_multiples_equiv p n hp).symm)
    _ = p ^ n := by simp

theorem card_zmod_chart_of_pos (p k : ℕ) (hp : 0 < p) (hk : 0 < k) (a b : ZMod (p ^ k)) :
    Nat.card (ChartPoints (p : ZMod (p ^ k)) a b) = p ^ (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [Nat.succ_sub_one] using card_zmod_chart p n hp a b

/-- Ring divisibility by `p^h` is equivalent to integer divisibility of the
canonical representative when `h ≤ k`. This includes the case `h = 0`. -/
theorem power_dvd_iff_val_dvd {p k h : ℕ} (hp : 0 < p) (hh : h ≤ k) (x : ZMod (p ^ k)) :
    ((p : ZMod (p ^ k)) ^ h ∣ x) ↔ p ^ h ∣ x.val := by
  let : NeZero (p ^ k) := ⟨(pow_pos hp _).ne'⟩
  rw [← Nat.cast_pow]
  constructor
  · rintro ⟨y, hy⟩
    rw [hy, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hh)).mpr (dvd_mul_right _ _)
  · rintro ⟨i, hi⟩
    refine ⟨(i : ZMod (p ^ k)), ?_⟩
    rw [← Nat.cast_mul, ← hi, ZMod.natCast_zmod_val]

/-- Reduction from modulus `p^k` to a power of `p` dividing it. -/
def reducePower {p k h : ℕ} (hh : h ≤ k) : ZMod (p ^ k) →+* ZMod (p ^ h) :=
  ZMod.castHom (Nat.pow_dvd_pow p hh) _

theorem reducePower_eq_zero_iff {p k h : ℕ} (hp : 0 < p) (hh : h ≤ k) (x : ZMod (p ^ k)) :
    reducePower hh x = 0 ↔ (p : ZMod (p ^ k)) ^ h ∣ x := by
  let : NeZero (p ^ k) := ⟨(pow_pos hp _).ne'⟩
  have hcast : reducePower hh x = (x.val : ZMod (p ^ h)) := calc
    _ = reducePower hh (x.val : ZMod (p ^ k)) := congrArg _ (ZMod.natCast_zmod_val x).symm
    _ = _ := map_natCast _ _
  rw [hcast, ZMod.natCast_eq_zero_iff, power_dvd_iff_val_dvd hp hh]

theorem reducePower_eq_iff {p k h : ℕ} (hp : 0 < p) (hh : h ≤ k) (x y : ZMod (p ^ k)) :
    reducePower hh x = reducePower hh y ↔ (p : ZMod (p ^ k)) ^ h ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, reducePower_eq_zero_iff hp hh]

end InfinityDisk


namespace InfinityDisk

section Ring

variable {R : Type*} [CommRing R]

theorem infinity_unit_factor {t a b u v : R} {k : ℕ} (ht : t ^ k = 0)
    (hu : t ∣ u) (hv : t ∣ v) : IsUnit (1 - (a * u * v + b * v ^ 2)) := by
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨V, rfl⟩ := hv
  apply IsNilpotent.isUnit_one_sub
  refine ⟨k, ?_⟩
  have he : a * (t * U) * (t * V) + b * (t * V) ^ 2 =
      t * (a * t * U * V + b * t * V ^ 2) := by ring
  rw [he, mul_pow, ht, zero_mul]

theorem infinity_dvd_iff_cube {t a b u v d : R} {k : ℕ} (ht : t ^ k = 0)
    (hu : t ∣ u) (hv : t ∣ v) (he : v = u ^ 3 + a * u * v ^ 2 + b * v ^ 3) :
    d ∣ v ↔ d ∣ u ^ 3 := by
  have hfact : v * (1 - (a * u * v + b * v ^ 2)) = u ^ 3 := by
    calc
      _ = v - a * u * v ^ 2 - b * v ^ 3 := by ring
      _ = u ^ 3 := by nth_rewrite 1 [he]; ring
  rw [← hfact, (infinity_unit_factor ht hu hv).dvd_mul_right]

theorem infinity_sharper_divisibility {t a b u v : R} {k s : ℕ} (ht : t ^ k = 0)
    (hu : t ∣ u) (hv : t ∣ v) (hs : t ^ s ∣ u)
    (he : v = u ^ 3 + a * u * v ^ 2 + b * v ^ 3) : t ^ (7 * s) ∣ v - u ^ 3 := by
  obtain ⟨U, hU⟩ := hs
  have hv3 : t ^ (3 * s) ∣ v := by
    apply (infinity_dvd_iff_cube ht hu hv he).mpr
    refine ⟨U ^ 3, ?_⟩
    rw [hU, mul_pow, ← pow_mul, Nat.mul_comm s 3]
  obtain ⟨V, hV⟩ := hv3
  refine ⟨a * U * V ^ 2 + t ^ (2 * s) * b * V ^ 3, ?_⟩
  calc
    _ = a * u * v ^ 2 + b * v ^ 3 := by nth_rewrite 1 [he]; ring
    _ = _ := by
      rw [hV, hU]
      have h7 : 7 * s = s + 3 * s + 3 * s := by omega
      have h9 : 3 * s * 3 = 7 * s + 2 * s := by omega
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have h6 : 3 * s * 2 = 3 * s + 3 * s := by omega
      rw [h6, h9, h7, pow_add, pow_add, pow_add, pow_add]
      ring

end Ring

/-- Capped p-adic valuation of a residue, with the cap at the zero residue. -/
def cappedVal (p k : ℕ) (z : ZMod (p ^ k)) : ℕ :=
  if z.val = 0 then k else min k (z.val.factorization p)

theorem cappedVal_le (p k : ℕ) (z : ZMod (p ^ k)) : cappedVal p k z ≤ k := by
  unfold cappedVal
  split <;> omega

theorem power_dvd_iff_dvd_val {p k h : ℕ} [NeZero (p ^ k)] (hh : h ≤ k)
    (z : ZMod (p ^ k)) : (p : ZMod (p ^ k)) ^ h ∣ z ↔ p ^ h ∣ z.val := by
  constructor
  · rintro ⟨w, hw⟩
    rw [← ZMod.natCast_zmod_val w, ← Nat.cast_pow, ← Nat.cast_mul] at hw
    rw [hw, ZMod.val_natCast, Nat.dvd_mod_iff (Nat.pow_dvd_pow p hh)]
    exact dvd_mul_right _ _
  · rintro ⟨u, hu⟩
    refine ⟨(u : ZMod (p ^ k)), ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hu, ZMod.natCast_zmod_val]

theorem power_dvd_iff_le_cappedVal {p k h : ℕ} (hp : p.Prime) (hh : h ≤ k)
    (z : ZMod (p ^ k)) : (p : ZMod (p ^ k)) ^ h ∣ z ↔ h ≤ cappedVal p k z := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [power_dvd_iff_dvd_val hh]
  by_cases hz : z.val = 0
  · simp [cappedVal, hz, hh]
  · rw [hp.pow_dvd_iff_le_factorization hz]
    simp [cappedVal, hz, hh]

theorem power_dvd_cube_iff {p k h : ℕ} (hp : p.Prime) (hh : h ≤ k)
    (u : ZMod (p ^ k)) : (p : ZMod (p ^ k)) ^ h ∣ u ^ 3 ↔ h ≤ 3 * cappedVal p k u := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hval : (u ^ 3).val = u.val ^ 3 % (p ^ k) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.cast_pow, ZMod.val_natCast]
  rw [power_dvd_iff_dvd_val hh, hval, Nat.dvd_mod_iff (Nat.pow_dvd_pow p hh)]
  by_cases hu : u.val = 0
  · simp [cappedVal, hu, show h ≤ 3 * k by omega]
  · rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hu), Nat.factorization_pow]
    simp only [cappedVal, ite_eq_right hu, Finsupp.smul_apply, nsmul_eq_mul]
    omega

theorem capped_infinity_valuation {p k : ℕ} (hp : p.Prime) {a b u v : ZMod (p ^ k)}
    (hu : (p : ZMod (p ^ k)) ∣ u) (hv : (p : ZMod (p ^ k)) ∣ v)
    (he : v = u ^ 3 + a * u * v ^ 2 + b * v ^ 3) :
    cappedVal p k v = min k (3 * cappedVal p k u) := by
  have ht : (p : ZMod (p ^ k)) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have htail (h : ℕ) (hh : h ≤ k) : h ≤ cappedVal p k v ↔ h ≤ 3 * cappedVal p k u := by
    rw [← power_dvd_iff_le_cappedVal hp hh, infinity_dvd_iff_cube ht hu hv he,
      power_dvd_cube_iff hp hh u]
  apply le_antisymm
  · exact le_min (cappedVal_le p k v) ((htail _ (cappedVal_le p k v)).mp le_rfl)
  · exact (htail _ (min_le_left _ _)).mpr (min_le_right _ _)

theorem infinity_sharper_congruence {p k : ℕ} (hp : p.Prime) {a b u v : ZMod (p ^ k)}
    (hu : (p : ZMod (p ^ k)) ∣ u) (hv : (p : ZMod (p ^ k)) ∣ v)
    (he : v = u ^ 3 + a * u * v ^ 2 + b * v ^ 3) :
    (p : ZMod (p ^ k)) ^ min k (7 * cappedVal p k u) ∣ v - u ^ 3 := by
  have ht : (p : ZMod (p ^ k)) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hs : (p : ZMod (p ^ k)) ^ cappedVal p k u ∣ u :=
    (power_dvd_iff_le_cappedVal hp (cappedVal_le p k u) u).mpr le_rfl
  exact (pow_dvd_pow _ (min_le_right _ _)).trans (infinity_sharper_divisibility ht hu hv hs he)

end InfinityDisk


namespace InfinityDisk

/-- A residue whose natural representative is divisible by p^h is uniquely
represented by its quotient, which lies below p^(k-h). -/
def power_val_multiple_equiv {p k h : ℕ} [NeZero (p ^ k)]
    (hp : 0 < p) (hh : h ≤ k) :
    {z : ZMod (p ^ k) // p ^ h ∣ z.val} ≃ Fin (p ^ (k - h)) := by
  have hsplit : p ^ (k - h) * p ^ h = p ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < p ^ h := pow_pos hp _
  have hdecode (q : ℕ) (hq : q < p ^ (k - h)) : q * p ^ h < p ^ k := by
    rw [← hsplit]
    exact Nat.mul_lt_mul_of_pos_right hq hpos
  let toFin (z : {z : ZMod (p ^ k) // p ^ h ∣ z.val}) : Fin (p ^ (k - h)) :=
    ⟨z.val.val / p ^ h, (Nat.div_lt_iff_lt_mul hpos).2 (by
      simpa only [hsplit] using z.val.val_lt)⟩
  let fromFin (q : Fin (p ^ (k - h))) : {z : ZMod (p ^ k) // p ^ h ∣ z.val} :=
    ⟨((q.val * p ^ h : ℕ) : ZMod (p ^ k)), by
      rw [ZMod.val_natCast_of_lt (hdecode q.val q.isLt)]
      exact ⟨q.val, Nat.mul_comm q.val (p ^ h)⟩⟩
  refine ⟨toFin, fromFin, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change ((z.val.val / p ^ h * p ^ h : ℕ) : ZMod (p ^ k)) = z.val
    rw [Nat.div_mul_cancel z.property, ZMod.natCast_zmod_val]
  · intro q
    apply Fin.ext
    change (((q.val * p ^ h : ℕ) : ZMod (p ^ k))).val / p ^ h = q.val
    rw [ZMod.val_natCast_of_lt (hdecode q.val q.isLt), Nat.mul_div_cancel _ hpos]

theorem card_power_val_multiples {p k h : ℕ} [NeZero (p ^ k)]
    (hp : 0 < p) (hh : h ≤ k) :
    Fintype.card {z : ZMod (p ^ k) // p ^ h ∣ z.val} = p ^ (k - h) := by
  rw [Fintype.card_congr (power_val_multiple_equiv hp hh), Fintype.card_fin]

end InfinityDisk

namespace InfinityDisk

theorem chart_reduces_to_infinity_iff {p k j : ℕ} (hp : p.Prime) (hj : j ≤ k)
    {a b : ZMod (p ^ k)} (P : ChartPoints (p : ZMod (p ^ k)) a b) :
    (reducePower hj P.val.1 = 0 ∧ reducePower hj P.val.2 = 0) ↔
      (p : ZMod (p ^ k)) ^ j ∣ P.val.1 := by
  rw [reducePower_eq_zero_iff hp.pos hj, reducePower_eq_zero_iff hp.pos hj]
  apply and_iff_left_of_imp
  intro hu
  rw [power_dvd_iff_le_cappedVal hp hj] at hu ⊢
  rw [capped_infinity_valuation hp P.prop.1 P.prop.2.1 P.prop.2.2]
  omega

theorem chart_zero_parameter {p k : ℕ} {a b : ZMod (p ^ k)}
    (P : ChartPoints (p : ZMod (p ^ k)) a b) (hu : P.val.1 = 0) : P.val.2 = 0 := by
  have ht : (p : ZMod (p ^ k)) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨v, _, huniq⟩ := existsUnique_chart_coordinate a b ht P.prop.1
  exact (huniq _ P.prop.2).trans (huniq 0 ⟨dvd_zero _, by simp [cubicUpdate, hu]⟩).symm

/-- Normalized lifts over the exact infinity point at level `j`, with the last
coordinate divisible by `p^h`. -/
def InfinityTail (p k j h : ℕ) (a b : ZMod (p ^ k)) :=
  {P : ChartPoints (p : ZMod (p ^ k)) a b //
    (p : ZMod (p ^ k)) ^ j ∣ P.val.1 ∧ (p : ZMod (p ^ k)) ^ h ∣ P.val.2}

theorem infinity_tail_card {p k j h : ℕ} (hp : p.Prime) (hj0 : 1 ≤ j)
    (hj : j ≤ k) (hh : h ≤ k) (a b : ZMod (p ^ k)) :
    Nat.card (InfinityTail p k j h a b) = p ^ (k - max j ((h + 2) / 3)) := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m := max j ((h + 2) / 3)
  have hm : m ≤ k := by dsimp [m]; omega
  have hm1 : 1 ≤ m := hj0.trans (le_max_left _ _)
  have ht : (p : ZMod (p ^ k)) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  let project := chartProjectionEquiv a b ht
  have hchange (P : ChartPoints (p : ZMod (p ^ k)) a b) :
      ((p : ZMod (p ^ k)) ^ j ∣ P.val.1 ∧ (p : ZMod (p ^ k)) ^ h ∣ P.val.2) ↔
        p ^ m ∣ (project P).val.val := by
    change _ ↔ p ^ m ∣ P.val.1.val
    rw [← power_dvd_iff_dvd_val hm, power_dvd_iff_le_cappedVal hp hj,
      power_dvd_iff_le_cappedVal hp hh, power_dvd_iff_le_cappedVal hp hm,
      capped_infinity_valuation hp P.prop.1 P.prop.2.1 P.prop.2.2]
    dsimp [m]
    omega
  have hinner {u : ZMod (p ^ k)} (hu : p ^ m ∣ u.val) : (p : ZMod (p ^ k)) ∣ u := by
    have hdiv := (power_dvd_iff_dvd_val hm u).mpr hu
    have hone : (p : ZMod (p ^ k)) ^ 1 ∣ (p : ZMod (p ^ k)) ^ m := pow_dvd_pow _ hm1
    rw [pow_one] at hone
    exact hone.trans hdiv
  let dropInner := Equiv.subtypeSubtypeEquivSubtype
    (p := fun u : ZMod (p ^ k) => (p : ZMod (p ^ k)) ∣ u)
    (q := fun u : ZMod (p ^ k) => p ^ m ∣ u.val) (fun {u} hu => hinner (u := u) hu)
  let equiv := ((project.subtypeEquiv hchange).trans dropInner).trans (power_val_multiple_equiv hp.pos hm)
  exact (Nat.card_congr equiv).trans (by simp [m])

end InfinityDisk

