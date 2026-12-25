import Mathlib.Tactic

namespace ECDLP.R408J0

/-- Eisenstein norm N(a, b) = a^2 - a*b + b^2 over any CommRing R. -/
def twistNorm {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Eisenstein trace T(a, b) = 2*a - b over any CommRing R. -/
def twistTrace {R : Type*} [CommRing R] (a b : R) : R :=
  2 * a - b

/-- Elliptic-curve group order N(a - 1, b) associated to Frobenius (a, b). -/
def twistOrder {R : Type*} [CommRing R] (a b : R) : R :=
  twistNorm (a - 1) b

/-- All 6 unit-multiples of (a, b) under {1, -1, omega, -omega, omega^2, -omega^2}
have identical norm p = twistNorm a b. -/
theorem sextic_unit_norms {R : Type*} [CommRing R] (a b : R) :
    twistNorm a b = twistNorm a b ∧
    twistNorm (-a) (-b) = twistNorm a b ∧
    twistNorm (-b) (a - b) = twistNorm a b ∧
    twistNorm b (b - a) = twistNorm a b ∧
    twistNorm (b - a) (-a) = twistNorm a b ∧
    twistNorm (a - b) a = twistNorm a b := by
  unfold twistNorm
  exact ⟨rfl, by ring, by ring, by ring, by ring, by ring⟩

/-- Half-orbit (order-3 rotation {1, omega, omega^2}) trace moments:
sum = 0, sum of squares = 6*p, sum of 4th powers = 18*p^2. -/
theorem cubic_orbit_trace_moments {R : Type*} [CommRing R] (a b : R) :
    let p := twistNorm a b
    let t0 := twistTrace a b
    let t2 := twistTrace (-b) (a - b)
    let t4 := twistTrace (b - a) (-a)
    t0 + t2 + t4 = 0 ∧
    t0 ^ 2 + t2 ^ 2 + t4 ^ 2 = 6 * p ∧
    t0 ^ 4 + t2 ^ 4 + t4 ^ 4 = 18 * p ^ 2 := by
  dsimp only [twistNorm, twistTrace]
  exact ⟨by ring, by ring, by ring⟩

/-- All odd trace moments (1st, 3rd, 5th) across the 6 sextic twists vanish identically. -/
theorem sextic_odd_trace_moments {R : Type*} [CommRing R] (a b : R) :
    let t0 := twistTrace a b
    let t1 := twistTrace (-a) (-b)
    let t2 := twistTrace (-b) (a - b)
    let t3 := twistTrace b (b - a)
    let t4 := twistTrace (b - a) (-a)
    let t5 := twistTrace (a - b) a
    t0 + t1 + t2 + t3 + t4 + t5 = 0 ∧
    t0 ^ 3 + t1 ^ 3 + t2 ^ 3 + t3 ^ 3 + t4 ^ 3 + t5 ^ 3 = 0 ∧
    t0 ^ 5 + t1 ^ 5 + t2 ^ 5 + t3 ^ 5 + t4 ^ 5 + t5 ^ 5 = 0 := by
  dsimp only [twistTrace]
  exact ⟨by ring, by ring, by ring⟩

/-- Even trace moments (2nd and 4th) across the 6 sextic twists:
sum t_i^2 = 12*p and sum t_i^4 = 36*p^2 where p = twistNorm a b. -/
theorem sextic_even_trace_moments {R : Type*} [CommRing R] (a b : R) :
    let p := twistNorm a b
    let t0 := twistTrace a b
    let t1 := twistTrace (-a) (-b)
    let t2 := twistTrace (-b) (a - b)
    let t3 := twistTrace b (b - a)
    let t4 := twistTrace (b - a) (-a)
    let t5 := twistTrace (a - b) a
    t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 + t5 ^ 2 = 12 * p ∧
    t0 ^ 4 + t1 ^ 4 + t2 ^ 4 + t3 ^ 4 + t4 ^ 4 + t5 ^ 4 = 36 * p ^ 2 := by
  dsimp only [twistNorm, twistTrace]
  exact ⟨by ring, by ring⟩

/-- Group orders N_i = N(a_i - 1, b_i) across the 6 sextic twists sum to 6*(p + 1),
with centered 2nd moment 12*p and centered 4th moment 36*p^2. -/
theorem sextic_order_sum_and_moments {R : Type*} [CommRing R] (a b : R) :
    let p := twistNorm a b
    let n0 := twistOrder a b
    let n1 := twistOrder (-a) (-b)
    let n2 := twistOrder (-b) (a - b)
    let n3 := twistOrder b (b - a)
    let n4 := twistOrder (b - a) (-a)
    let n5 := twistOrder (a - b) a
    n0 + n1 + n2 + n3 + n4 + n5 = 6 * (p + 1) ∧
    (n0 - (p + 1)) ^ 2 + (n1 - (p + 1)) ^ 2 + (n2 - (p + 1)) ^ 2 +
      (n3 - (p + 1)) ^ 2 + (n4 - (p + 1)) ^ 2 + (n5 - (p + 1)) ^ 2 = 12 * p ∧
    (n0 - (p + 1)) ^ 4 + (n1 - (p + 1)) ^ 4 + (n2 - (p + 1)) ^ 4 +
      (n3 - (p + 1)) ^ 4 + (n4 - (p + 1)) ^ 4 + (n5 - (p + 1)) ^ 4 = 36 * p ^ 2 := by
  dsimp only [twistOrder, twistNorm]
  exact ⟨by ring, by ring, by ring⟩

/-- Target theorem ECDLP.R408J0.H2: Over any CommRing R, the 6 Eisenstein unit-multiples
of (a, b) all have norm p = N(a, b), their traces satisfy sum t_i = 0, sum t_i^2 = 12*p,
sum t_i^4 = 36*p^2, and their group orders N(a_i - 1, b_i) sum to 6*(p + 1). -/
theorem H2 {R : Type*} [CommRing R] (a b : R) :
    let p := twistNorm a b
    let t0 := twistTrace a b
    let t1 := twistTrace (-a) (-b)
    let t2 := twistTrace (-b) (a - b)
    let t3 := twistTrace b (b - a)
    let t4 := twistTrace (b - a) (-a)
    let t5 := twistTrace (a - b) a
    let n0 := twistOrder a b
    let n1 := twistOrder (-a) (-b)
    let n2 := twistOrder (-b) (a - b)
    let n3 := twistOrder b (b - a)
    let n4 := twistOrder (b - a) (-a)
    let n5 := twistOrder (a - b) a
    (twistNorm (-a) (-b) = p ∧
     twistNorm (-b) (a - b) = p ∧
     twistNorm b (b - a) = p ∧
     twistNorm (b - a) (-a) = p ∧
     twistNorm (a - b) a = p) ∧
    (t0 + t1 + t2 + t3 + t4 + t5 = 0) ∧
    (t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 + t5 ^ 2 = 12 * p) ∧
    (t0 ^ 4 + t1 ^ 4 + t2 ^ 4 + t3 ^ 4 + t4 ^ 4 + t5 ^ 4 = 36 * p ^ 2) ∧
    (n0 + n1 + n2 + n3 + n4 + n5 = 6 * (p + 1)) := by
  dsimp only [twistOrder, twistNorm, twistTrace]
  exact ⟨⟨by ring, by ring, by ring, by ring, by ring⟩, by ring, by ring, by ring, by ring⟩

end ECDLP.R408J0
