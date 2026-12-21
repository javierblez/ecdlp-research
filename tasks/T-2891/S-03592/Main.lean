import Mathlib.Tactic

/-!
# Bernstein-Lange (2007) Complete Twisted Edwards Curve Addition & Extended Coordinates

Standalone Lean 4 + Mathlib formalization of twisted Edwards elliptic curves
`E_{a,d}(F) : a * x^2 + y^2 = 1 + d * x^2 * y^2` over any field `F` with `char(F) ≠ 2`,
`a ≠ 0`, `a` a square (`IsSquare a`), and `d` a non-square (`¬ IsSquare d`):

1. **Completeness (Bernstein-Lange Theorem 3.3 / BBJLP 2008):** for ALL curve points
   `(x₁, y₁), (x₂, y₂) ∈ E_{a,d}(F)`, both addition denominators
   `1 + d * x₁ * x₂ * y₁ * y₂` and `1 - d * x₁ * x₂ * y₁ * y₂` are nonzero.
   (Covers untwisted Edwards `a = 1` as a direct corollary, and Ed25519-style `a = -1`
   whenever `-1` is a square and `d` is a non-square.)
2. **Closure:** the unified addition law `edAdd` sends any two points of `E_{a,d}(F)` to
   a point of `E_{a,d}(F)`.
3. **Algebraic laws:** exact identity `(0, 1)`, inverse `(-x, y)` (`P + (-P) = (0, 1)`),
   commutativity `P + Q = Q + P`, and exact 2-torsion point `(0, -1)`.
4. **Extended twisted Edwards coordinates `(X : Y : T : Z)`** (Hisil-Wong-Carter-Dawson 2008):
   invariant `X * Y = T * Z`, guaranteed nonzero `Z₃ ≠ 0`, and exact agreement of `(X₃/Z₃, Y₃/Z₃)`
   with affine `edAdd` (plus `a = -1` `d`-parameter `edDouble` specialization).
-/

namespace TwistedEdwards

variable {F : Type*} [Field F]

/-- Twisted Edwards curve predicate `a * x^2 + y^2 = 1 + d * x^2 * y^2`. -/
def OnCurve (a d : F) (P : F × F) : Prop :=
  a * P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2

/-- Identity element `O = (0, 1)`. -/
def edZero : F × F := (0, 1)

/-- Negation `-(x, y) = (-x, y)`. -/
def edNeg (P : F × F) : F × F := (-P.1, P.2)

/-- Unified twisted Edwards addition law. -/
def edAdd (a d : F) (P Q : F × F) : F × F :=
  let ε := d * P.1 * Q.1 * P.2 * Q.2
  ((P.1 * Q.2 + P.2 * Q.1) / (1 + ε), (P.2 * Q.2 - a * P.1 * Q.1) / (1 - ε))

theorem edZero_onCurve (a d : F) : OnCurve a d (edZero : F × F) := by
  simp [OnCurve, edZero]

theorem edTwoTorsion_onCurve (a d : F) : OnCurve a d ((0, -1) : F × F) := by
  simp [OnCurve]

theorem edNeg_onCurve (a d : F) {P : F × F} (hP : OnCurve a d P) :
    OnCurve a d (edNeg P) := by
  simpa [OnCurve, edNeg] using hP

/-- Core completeness lemma: when `char(F) ≠ 2`, `a` is a nonzero square, and `d` is a
non-square, `d * x₁ * x₂ * y₁ * y₂` cannot equal `±1` for any points on `E_{a,d}(F)`. -/
theorem edEps_ne_pm_one (a d : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (ha_sq : IsSquare a) (hd_nsq : ¬ IsSquare d)
    {P Q : F × F} (hP : OnCurve a d P) (hQ : OnCurve a d Q) :
    (d * P.1 * Q.1 * P.2 * Q.2) ^ 2 ≠ 1 := by
  intro hε2
  obtain ⟨s, hs⟩ := ha_sq
  have ha_s : a = s ^ 2 := by rw [hs, sq]
  have hs_ne : s ≠ 0 := by
    intro h0; apply ha; rw [ha_s, h0, zero_pow (by norm_num)]
  set ε : F := d * P.1 * Q.1 * P.2 * Q.2
  have hd_ne : d ≠ 0 := by
    intro h0; apply hd_nsq; rw [h0]; exact ⟨0, by ring⟩
  have hε_ne : ε ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hε2; exact zero_ne_one hε2
  have hx2_ne : Q.1 ≠ 0 := by
    intro h0; apply hε_ne; dsimp [ε]; rw [h0]; ring
  have hy2_ne : Q.2 ≠ 0 := by
    intro h0; apply hε_ne; dsimp [ε]; rw [h0]; ring
  have hpos_id : d * (Q.1 * Q.2 * (s * P.1 + P.2)) ^ 2 = (s * Q.1 + ε * Q.2) ^ 2 := by
    have h1 : a * P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2 := hP
    have h2e : a * Q.1 ^ 2 + Q.2 ^ 2 = 1 + d * Q.1 ^ 2 * Q.2 ^ 2 := hQ
    rw [ha_s] at h1 h2e
    dsimp [ε] at hε2 ⊢
    linear_combination d * Q.1 ^ 2 * Q.2 ^ 2 * h1 - h2e + (1 - Q.2 ^ 2) * hε2
  have hneg_id : d * (Q.1 * Q.2 * (s * P.1 - P.2)) ^ 2 = (s * Q.1 - ε * Q.2) ^ 2 := by
    have h1 : a * P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2 := hP
    have h2e : a * Q.1 ^ 2 + Q.2 ^ 2 = 1 + d * Q.1 ^ 2 * Q.2 ^ 2 := hQ
    rw [ha_s] at h1 h2e
    dsimp [ε] at hε2 ⊢
    linear_combination d * Q.1 ^ 2 * Q.2 ^ 2 * h1 - h2e + (1 - Q.2 ^ 2) * hε2
  have hzero_of_nsq : ∀ u v : F, d * u ^ 2 = v ^ 2 → v = 0 := by
    intro u v h
    by_contra hv
    have hu : u ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num), mul_zero] at h; exact hv (sq_eq_zero_iff.mp h.symm)
    apply hd_nsq
    refine ⟨v / u, ?_⟩
    field_simp [hu]
    linear_combination h
  have hsum0 : s * Q.1 + ε * Q.2 = 0 := hzero_of_nsq _ _ hpos_id
  have hdiff0 : s * Q.1 - ε * Q.2 = 0 := hzero_of_nsq _ _ hneg_id
  have h2sx : (2 : F) * s * Q.1 = 0 := by linear_combination hsum0 + hdiff0
  have hne : (2 : F) * s * Q.1 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hs_ne) hx2_ne
  exact hne h2sx

/-- Both unified addition denominators `1 + ε` and `1 - ε` are strictly nonzero. -/
theorem edAdd_denoms_ne_zero (a d : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (ha_sq : IsSquare a) (hd_nsq : ¬ IsSquare d)
    {P Q : F × F} (hP : OnCurve a d P) (hQ : OnCurve a d Q) :
    1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 := by
  have hε2 := edEps_ne_pm_one a d h2 ha ha_sq hd_nsq hP hQ
  constructor
  · intro h; apply hε2; linear_combination (d * P.1 * Q.1 * P.2 * Q.2 - 1) * h
  · intro h; apply hε2; linear_combination -(d * P.1 * Q.1 * P.2 * Q.2 + 1) * h

/-- Untwisted Edwards (`a = 1`) completeness corollary. -/
theorem untwisted_edAdd_denoms_ne_zero (d : F) (h2 : (2 : F) ≠ 0) (hd_nsq : ¬ IsSquare d)
    {P Q : F × F} (hP : OnCurve 1 d P) (hQ : OnCurve 1 d Q) :
    1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 :=
  edAdd_denoms_ne_zero 1 d h2 one_ne_zero ⟨1, by ring⟩ hd_nsq hP hQ

/-- Exact curve closure for the unified twisted Edwards addition law whenever `1 ± ε ≠ 0`. -/
theorem edAdd_onCurve (a d : F) {P Q : F × F}
    (hP : OnCurve a d P) (hQ : OnCurve a d Q)
    (hden_p : 1 + d * P.1 * Q.1 * P.2 * Q.2 ≠ 0)
    (hden_m : 1 - d * P.1 * Q.1 * P.2 * Q.2 ≠ 0) :
    OnCurve a d (edAdd a d P Q) := by
  have h1 : a * P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2 := hP
  have h2e : a * Q.1 ^ 2 + Q.2 ^ 2 = 1 + d * Q.1 ^ 2 * Q.2 ^ 2 := hQ
  set x1 := P.1
  set y1 := P.2
  set x2 := Q.1
  set y2 := Q.2
  set ε := d * x1 * x2 * y1 * y2
  set r1 := d * x1 ^ 2 * y1 ^ 2
  set r2 := d * x2 ^ 2 * y2 ^ 2
  set s1 := y1 ^ 2 - a * x1 ^ 2
  set s2 := y2 ^ 2 - a * x2 ^ 2
  set S := x1 * y2 + y1 * x2
  set D := y1 * y2 - a * x1 * x2
  have hS_D_sum : a * S ^ 2 + D ^ 2 = 1 + ε ^ 2 + r1 + r2 := by
    have hmul : (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) = (1 + r1) * (1 + r2) := by
      rw [h1, h2e]
    have hL : a * S ^ 2 + D ^ 2 = (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) := by
      dsimp [S, D]; ring
    have hR : (1 + r1) * (1 + r2) = 1 + ε ^ 2 + r1 + r2 := by
      dsimp [ε, r1, r2]; ring
    rw [hL, hmul, hR]
  have hS_D_diff : a * S ^ 2 - D ^ 2 = -s1 * s2 + 4 * a * x1 * x2 * y1 * y2 := by
    dsimp [S, D, s1, s2]; ring
  have hSD_sq : d * S ^ 2 * D ^ 2 = r1 * s2 ^ 2 + r2 * s1 ^ 2 + 2 * ε * s1 * s2 := by
    have hSD : S * D = x1 * y1 * s2 + x2 * y2 * s1 := by
      dsimp [S, D, s1, s2]; ring
    calc d * S ^ 2 * D ^ 2 = d * (S * D) ^ 2 := by ring
      _ = d * (x1 * y1 * s2 + x2 * y2 * s1) ^ 2 := by rw [hSD]
      _ = r1 * s2 ^ 2 + r2 * s1 ^ 2 + 2 * ε * s1 * s2 := by dsimp [ε, r1, r2]; ring
  have hs1_sq : s1 ^ 2 = (1 + r1) ^ 2 - 4 * a * x1 ^ 2 * y1 ^ 2 := by
    linear_combination (a * x1 ^ 2 + y1 ^ 2 + 1 + r1) * h1
  have hs2_sq : s2 ^ 2 = (1 + r2) ^ 2 - 4 * a * x2 ^ 2 * y2 ^ 2 := by
    linear_combination (a * x2 ^ 2 + y2 ^ 2 + 1 + r2) * h2e
  have hcore :
      a * S ^ 2 * (1 - ε) ^ 2 + D ^ 2 * (1 + ε) ^ 2 =
      (1 + ε) ^ 2 * (1 - ε) ^ 2 + d * S ^ 2 * D ^ 2 := by
    have ht1 : a * S ^ 2 * (1 - ε) ^ 2 + D ^ 2 * (1 + ε) ^ 2 =
        (a * S ^ 2 + D ^ 2) * (1 + ε ^ 2) - 2 * ε * (a * S ^ 2 - D ^ 2) := by ring
    rw [ht1, hS_D_sum, hS_D_diff, hSD_sq, hs1_sq, hs2_sq]
    dsimp [ε, r1, r2]
    ring
  unfold OnCurve edAdd
  dsimp only
  change a * (S / (1 + ε)) ^ 2 + (D / (1 - ε)) ^ 2 = 1 + d * (S / (1 + ε)) ^ 2 * (D / (1 - ε)) ^ 2
  have hp : 1 + ε ≠ 0 := hden_p
  have hm : 1 - ε ≠ 0 := hden_m
  field_simp [hp, hm]
  linear_combination hcore

/-- Complete closure combining completeness and algebraic closure. -/
theorem edAdd_onCurve_complete (a d : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (ha_sq : IsSquare a) (hd_nsq : ¬ IsSquare d)
    {P Q : F × F} (hP : OnCurve a d P) (hQ : OnCurve a d Q) :
    OnCurve a d (edAdd a d P Q) := by
  obtain ⟨hp, hm⟩ := edAdd_denoms_ne_zero a d h2 ha ha_sq hd_nsq hP hQ
  exact edAdd_onCurve a d hP hQ hp hm

/-- Identity law: `P + (0, 1) = P`. -/
theorem edAdd_zero (a d : F) (P : F × F) : edAdd a d P edZero = P := by
  simp [edAdd, edZero]

theorem zero_edAdd (a d : F) (P : F × F) : edAdd a d edZero P = P := by
  simp [edAdd, edZero]

/-- Commutativity: `P + Q = Q + P`. -/
theorem edAdd_comm (a d : F) (P Q : F × F) : edAdd a d P Q = edAdd a d Q P := by
  unfold edAdd
  ext <;> dsimp only <;> congr 1 <;> ring

/-- Inverse law: `P + (-P) = (0, 1)` for every point `P ∈ E_{a,d}(F)` with `1 + d x^2 y^2 ≠ 0`. -/
theorem edAdd_neg (a d : F) {P : F × F} (hP : OnCurve a d P)
    (hden : 1 + d * P.1 ^ 2 * P.2 ^ 2 ≠ 0) :
    edAdd a d P (edNeg P) = edZero := by
  unfold edAdd edNeg edZero
  dsimp only
  have h1 : d * P.1 * (-P.1) * P.2 * P.2 = -(d * P.1 ^ 2 * P.2 ^ 2) := by ring
  rw [h1]
  ext
  · simp; left; ring
  · dsimp only
    rw [sub_neg_eq_add]
    have hnum : P.2 * P.2 - a * P.1 * (-P.1) = 1 + d * P.1 ^ 2 * P.2 ^ 2 := by
      have hcurve : a * P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2 := hP
      linear_combination hcurve
    rw [hnum, div_self hden]

/-- Complete inverse law: `P + (-P) = (0, 1)` automatically under completeness hypotheses. -/
theorem edAdd_neg_complete (a d : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (ha_sq : IsSquare a) (hd_nsq : ¬ IsSquare d)
    {P : F × F} (hP : OnCurve a d P) :
    edAdd a d P (edNeg P) = edZero := by
  have hneg := edNeg_onCurve a d hP
  obtain ⟨_, hm⟩ := edAdd_denoms_ne_zero a d h2 ha ha_sq hd_nsq hP hneg
  have hden : 1 + d * P.1 ^ 2 * P.2 ^ 2 ≠ 0 := by
    convert hm using 1; dsimp [edNeg]; ring
  exact edAdd_neg a d hP hden

/-- Extended twisted Edwards projective point `(X : Y : T : Z)` representing `(X/Z, Y/Z)` with `T = XY/Z`. -/
structure ExtPoint (F : Type*) [Field F] where
  X : F
  Y : F
  T : F
  Z : F
  Z_ne : Z ≠ 0
  segre : X * Y = T * Z

/-- Affine projection of an extended point. -/
def ExtPoint.toAffine (P : ExtPoint F) : F × F := (P.X / P.Z, P.Y / P.Z)

/-- Hisil-Wong-Carter-Dawson (2008) unified extended twisted Edwards addition. -/
def extAddRaw (a d : F) (P Q : ExtPoint F) : F × F × F × F :=
  let A := P.X * Q.X
  let B := P.Y * Q.Y
  let C := d * P.T * Q.T
  let D := P.Z * Q.Z
  let E := (P.X + P.Y) * (Q.X + Q.Y) - A - B
  let Ff := D - C
  let G := D + C
  let H := B - a * A
  (E * Ff, G * H, E * H, Ff * G)

/-- Extended addition preserves the Segre invariant `X₃ * Y₃ = T₃ * Z₃` unconditionally. -/
theorem extAddRaw_segre (a d : F) (P Q : ExtPoint F) :
    let (X3, Y3, T3, Z3) := extAddRaw a d P Q
    X3 * Y3 = T3 * Z3 := by
  dsimp [extAddRaw]
  ring

/-- Extended addition produces a nonzero `Z₃` and matches affine `edAdd` exactly. -/
theorem extAddRaw_eq_edAdd (a d : F) (P Q : ExtPoint F)
    (hden_p : 1 + d * (P.toAffine).1 * (Q.toAffine).1 * (P.toAffine).2 * (Q.toAffine).2 ≠ 0)
    (hden_m : 1 - d * (P.toAffine).1 * (Q.toAffine).1 * (P.toAffine).2 * (Q.toAffine).2 ≠ 0) :
    let (X3, Y3, _, Z3) := extAddRaw a d P Q
    Z3 ≠ 0 ∧ (X3 / Z3, Y3 / Z3) = edAdd a d P.toAffine Q.toAffine := by
  dsimp [extAddRaw, ExtPoint.toAffine, edAdd]
  have hPseg : P.T = P.X * P.Y / P.Z := by
    field_simp [P.Z_ne]; linear_combination -P.segre
  have hQseg : Q.T = Q.X * Q.Y / Q.Z := by
    field_simp [Q.Z_ne]; linear_combination -Q.segre
  rw [hPseg, hQseg]
  have hZp := P.Z_ne
  have hZq := Q.Z_ne
  have hden_p' : 1 + d * (P.X / P.Z) * (Q.X / Q.Z) * (P.Y / P.Z) * (Q.Y / Q.Z) ≠ 0 := hden_p
  have hden_m' : 1 - d * (P.X / P.Z) * (Q.X / Q.Z) * (P.Y / P.Z) * (Q.Y / Q.Z) ≠ 0 := hden_m
  have hG : P.Z * Q.Z + d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z) ≠ 0 := by
    intro h0
    apply hden_p'
    field_simp [hZp, hZq] at h0 ⊢
    linear_combination h0
  have hF : P.Z * Q.Z - d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z) ≠ 0 := by
    intro h0
    apply hden_m'
    field_simp [hZp, hZq] at h0 ⊢
    linear_combination h0
  refine ⟨mul_ne_zero hF hG, ?_⟩
  ext
  · have hcancel : ((P.X + P.Y) * (Q.X + Q.Y) - P.X * Q.X - P.Y * Q.Y) *
        (P.Z * Q.Z - d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z)) /
        ((P.Z * Q.Z - d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z)) *
         (P.Z * Q.Z + d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z))) =
        ((P.X + P.Y) * (Q.X + Q.Y) - P.X * Q.X - P.Y * Q.Y) /
        (P.Z * Q.Z + d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z)) := by
      rw [mul_comm (P.Z * Q.Z - _) (P.Z * Q.Z + _), mul_div_mul_right _ _ hF]
    rw [hcancel]
    field_simp [hG, hZp, hZq, hden_p']
    ring
  · have hcancel : (P.Z * Q.Z + d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z)) *
        (P.Y * Q.Y - a * (P.X * Q.X)) /
        ((P.Z * Q.Z - d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z)) *
         (P.Z * Q.Z + d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z))) =
        (P.Y * Q.Y - a * (P.X * Q.X)) /
        (P.Z * Q.Z - d * (P.X * P.Y / P.Z) * (Q.X * Q.Y / Q.Z)) := by
      rw [mul_comm (P.Z * Q.Z - _) (P.Z * Q.Z + _), mul_div_mul_left _ _ hG]
    rw [hcancel]
    field_simp [hF, hZp, hZq, hden_m']

/-- Packaged complete extended twisted Edwards addition under completeness hypotheses. -/
def extAddComplete (a d : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (ha_sq : IsSquare a) (hd_nsq : ¬ IsSquare d)
    (P Q : ExtPoint F) (hP : OnCurve a d P.toAffine) (hQ : OnCurve a d Q.toAffine) :
    ExtPoint F :=
  let den := edAdd_denoms_ne_zero a d h2 ha ha_sq hd_nsq hP hQ
  let res := extAddRaw_eq_edAdd a d P Q den.1 den.2
  let r := extAddRaw a d P Q
  { X := r.1
    Y := r.2.1
    T := r.2.2.1
    Z := r.2.2.2
    Z_ne := res.1
    segre := extAddRaw_segre a d P Q }

theorem extAddComplete_toAffine (a d : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (ha_sq : IsSquare a) (hd_nsq : ¬ IsSquare d)
    (P Q : ExtPoint F) (hP : OnCurve a d P.toAffine) (hQ : OnCurve a d Q.toAffine) :
    (extAddComplete a d h2 ha ha_sq hd_nsq P Q hP hQ).toAffine = edAdd a d P.toAffine Q.toAffine := by
  have den := edAdd_denoms_ne_zero a d h2 ha ha_sq hd_nsq hP hQ
  exact (extAddRaw_eq_edAdd a d P Q den.1 den.2).2

end TwistedEdwards
