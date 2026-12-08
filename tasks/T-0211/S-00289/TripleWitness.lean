import Mathlib

open scoped BigOperators

namespace TinyCurve

abbrev XY := ZMod 7 × ZMod 7
abbrev Pt := Option XY

def onCurve (a : XY) : Prop := a.2^2 = a.1^3 + a.1 + 6

instance (a : XY) : Decidable (onCurve a) := inferInstanceAs (Decidable (a.2^2 = a.1^3 + a.1 + 6))

def base : Pt := some (1,1)

/-- The displayed candidates for the successive multiples, checked by the addition law below. -/
def table (n : ZMod 11) : Pt :=
  match n.val with
  | 0 => none
  | 1 => some (1,1)
  | 2 => some (2,4)
  | 3 => some (6,5)
  | 4 => some (4,5)
  | 5 => some (3,1)
  | 6 => some (3,6)
  | 7 => some (4,2)
  | 8 => some (6,2)
  | 9 => some (2,3)
  | 10 => some (1,6)
  | _ => none

end TinyCurve

namespace TinyCurve

/-- The projective Weierstrass model with affine equation y² = x³ + x + 6. -/
def geometricModel : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 1, 6⟩

theorem discriminant_eq_one : geometricModel.Δ = (1 : ZMod 7) := by decide

/-- The actual Weierstrass discriminant is a unit, so the projective curve is nonsingular. -/
theorem geometricModel_elliptic : geometricModel.IsElliptic := by
  constructor
  rw [discriminant_eq_one]
  exact isUnit_one

/-- With Z = 0 every nonzero solution of the homogeneous equation is a multiple of [0:1:0]. -/
theorem projective_infinity_unique (x y : ZMod 7) (hn : x ≠ 0 ∨ y ≠ 0)
    (hcurve : y^2 * 0 = x^3 + x*0^2 + 6*0^3) :
    ∃ c : ZMod 7, c ≠ 0 ∧ x = c*0 ∧ y = c*1 := by
  have hx : x = 0 := by
    have hc : x ^ 3 = 0 := by simpa using hcurve.symm
    have cube_check : ∀ a : ZMod 7, a^3 = 0 → a = 0 := by decide
    exact cube_check x hc
  have hy : y ≠ 0 := hn.resolve_left (by simp [hx])
  exact ⟨y, hy, by simp [hx], by simp⟩
/-- Add the unique point at infinity to the full affine solution set. -/
def rationalPoints : Finset Pt :=
  insert none ((Finset.univ.filter (fun a : XY => a.2^2 = a.1^3 + a.1 + 6)).image some)

theorem infinity_mem_rationalPoints : (none : Pt) ∈ rationalPoints :=
  Finset.mem_insert_self _ _

theorem affine_mem_rationalPoints (a : XY) : some a ∈ rationalPoints ↔ onCurve a := by
  simp [rationalPoints, Finset.mem_image, onCurve]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem rationalPoints_card : rationalPoints.card = 11 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem table_injective : Function.Injective table := by
  have h : ∀ i j : ZMod 11, table i = table j → i = j := by decide
  exact fun {i j} hij => h i j hij

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem table_image : (Finset.univ : Finset (ZMod 11)).image table = rationalPoints := by decide

theorem table_bijOn : Set.BijOn table Set.univ (↑rationalPoints : Set Pt) := by
  refine ⟨?_, table_injective.injOn, ?_⟩
  · intro n _
    change table n ∈ rationalPoints
    rw [← table_image]
    exact Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩
  · intro x hx
    change x ∈ rationalPoints at hx
    rw [← table_image] at hx
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hx
    exact ⟨n, Set.mem_univ _, hn⟩

end TinyCurve

namespace TinyCurve

/-- In the field of seven elements, the fifth power is the inverse away from zero. -/
theorem slope_spec (num den : ZMod 7) (hden : den ≠ 0) :
    (num * den ^ 5) * den = num := by
  have inv : ∀ t : ZMod 7, t ≠ 0 → t ^ 5 * t = 1 := by decide
  rw [mul_assoc, inv den hden, mul_one]

/-- Return infinity for a vertical line; otherwise reflect its third intersection. -/
private def chordResult (a b : XY) (num den : ZMod 7) : Pt :=
  if den = 0 then none
  else
    let m := num * den ^ 5
    let x := m ^ 2 - a.1 - b.1
    some (x, m * (a.1 - x) - a.2)

/-- Affine chord-and-tangent addition for y²=x³+x+6, with infinity as identity. -/
def add : Pt → Pt → Pt
  | none, b => b
  | some a, none => some a
  | some a, some b =>
      if a.1 = b.1 then
        if a.2 = b.2 then chordResult a b (3 * a.1 ^ 2 + 1) (2 * a.2)
        else none
      else chordResult a b (b.2 - a.2) (b.1 - a.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Compute the equality on all 121 pairs in the supplied table. -/
theorem table_add (m n : ZMod 11) : add (table m) (table n) = table (m + n) := by
  revert m n; decide

/-- Successive addition starting at the point at infinity. -/
def iterateBase : ℕ → Pt
  | 0 => none
  | n + 1 => add (iterateBase n) base

theorem iterateBase_eq_table (n : ℕ) : iterateBase n = table (n : ZMod 11) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      iterateBase (n + 1) = add (iterateBase n) base := rfl
      _ = add (table (n : ZMod 11)) (table 1) := by rw [ih, show base = table 1 by decide]
      _ = table ((n : ZMod 11) + 1) := table_add (n : ZMod 11) 1
      _ = table ((n + 1 : ℕ) : ZMod 11) := by simp

end TinyCurve

namespace TinyCurve

/-- All ten finite abscissae, in increasing order of the forward index. -/
theorem abscissa_sequence :
    (List.range' 1 10).map (fun n : ℕ => (table (n : ZMod 11)).map Prod.fst) =
      ([some 1, some 2, some 6, some 4, some 3, some 3, some 4, some 6, some 2, some 1] :
        List (Option (ZMod 7))) := by decide

end TinyCurve

namespace TinyCurve

def X : Finset (ZMod 7) := {1, 2}

def Y : Finset (ZMod 7) := {1, 4}

/-- Keep finite table entries whose first affine coordinate lies in the prescribed set. -/
def liftCoords (C : Finset (ZMod 7)) : Finset (ZMod 11) :=
  Finset.univ.filter fun n => (table n).any (fun u => decide (u.1 ∈ C)) = true

/-- Ordered quadruples with equal pair sums, in the indicated additive group. -/
def pairSumEnergy {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) : ℕ :=
  (((S.product S).product (S.product S)).filter
    (fun u => u.1.1 + u.1.2 = u.2.1 + u.2.2)).card

/-- The coordinate ambient group here is the additive group of the base field. -/
def coordinateEnergy (C : Finset (ZMod 7)) : ℕ := pairSumEnergy C

private def tripleDomain {G : Type*} (S : Finset G) : Finset (G × (G × G)) :=
  S.product (S.product S)

private def returnCount {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) : ℕ :=
  ((tripleDomain S).filter fun u => u.1 + u.2.1 + u.2.2 ∈ S).card

/-- Count ordered triples of lifted points whose three-term sum remains in the lift.
The addition is in the index group of the point table. -/
def internalTripleCount (S : Finset (ZMod 11)) : ℕ := returnCount S

def totalTripleCount (S : Finset (ZMod 11)) : ℕ := (tripleDomain S).card

theorem liftCoords_X : liftCoords X = {1, 2, 9, 10} := by decide

theorem liftCoords_Y : liftCoords Y = {1, 4, 7, 10} := by decide

theorem coordinateEnergy_X : coordinateEnergy X = 6 := by decide

theorem coordinateEnergy_Y : coordinateEnergy Y = 6 := by decide

theorem internalTripleCount_X : internalTripleCount (liftCoords X) = 36 := by
  rw [liftCoords_X]
  decide

theorem internalTripleCount_Y : internalTripleCount (liftCoords Y) = 44 := by
  rw [liftCoords_Y]
  decide

theorem totalTripleCount_X : totalTripleCount (liftCoords X) = 64 := by
  rw [liftCoords_X]
  decide

theorem totalTripleCount_Y : totalTripleCount (liftCoords Y) = 64 := by
  rw [liftCoords_Y]
  decide

/-- For a symmetric lifted set the fourth summand is determined by the triple.
The two numerical counts are consequently also additive energies in the point group. -/
theorem internal_eq_point_energy (S : Finset (ZMod 11)) (hs : ∀ s ∈ S, -s ∈ S) :
    internalTripleCount S = pairSumEnergy S := by
  let G := ZMod 11
  unfold internalTripleCount returnCount pairSumEnergy
  apply Finset.card_bij (fun u _ => ((u.1,u.2.1),(-u.2.2,u.1+u.2.1+u.2.2)))
  · rintro ⟨a,b,c⟩ hu
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hu
    obtain ⟨ha,hbc⟩ := Finset.mem_product.mp hm
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩, Finset.mem_product.mpr ⟨hs c hc,ht⟩⟩, ?_⟩
    change a+b = -c+(a+b+c)
    abel
  · rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ heq
    have ha : a = d := congrArg (fun u : (G×G)×(G×G) => u.1.1) heq
    have hb : b = e := congrArg (fun u : (G×G)×(G×G) => u.1.2) heq
    have hc : -c = -f := congrArg (fun u : (G×G)×(G×G) => u.2.1) heq
    simp [ha,hb,neg_injective hc]
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hu
    obtain ⟨hm,heq⟩ := Finset.mem_filter.mp hu
    obtain ⟨hab,hcd⟩ := Finset.mem_product.mp hm
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    change a+b = c+d at heq
    have hret : a+b+(-c) = d := by rw [heq]; abel
    refine ⟨(a,b,-c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨ha, Finset.mem_product.mpr ⟨hb,hs c hc⟩⟩, ?_⟩, ?_⟩
    · change a+b+(-c) ∈ S
      rwa [hret]
    · change ((a,b),(-(-c),a+b+(-c))) = ((a,b),(c,d))
      simp [hret]

theorem pointEnergy_X : pairSumEnergy (liftCoords X) = 36 := by
  have hs : ∀ s ∈ liftCoords X, -s ∈ liftCoords X := by rw [liftCoords_X]; decide
  exact (internal_eq_point_energy _ hs).symm.trans internalTripleCount_X

theorem pointEnergy_Y : pairSumEnergy (liftCoords Y) = 44 := by
  have hs : ∀ s ∈ liftCoords Y, -s ∈ liftCoords Y := by rw [liftCoords_Y]; decide
  exact (internal_eq_point_energy _ hs).symm.trans internalTripleCount_Y

end TinyCurve

namespace TinyCurve

/-- The energy of a coordinate set does not uniquely determine the internal triple
count of its lifts, even with both sets restricted to this same cardinality. -/
theorem energy_does_not_determine_count :
    ¬ ∃ f : ℕ → ℕ, ∀ A : Finset (ZMod 7), A.card = 2 →
      internalTripleCount (liftCoords A) = f (coordinateEnergy A) := by
  rintro ⟨f,h⟩
  have hx := h X (by decide)
  have hy := h Y (by decide)
  rw [internalTripleCount_X, coordinateEnergy_X] at hx
  rw [internalTripleCount_Y, coordinateEnergy_Y] at hy
  omega

end TinyCurve
