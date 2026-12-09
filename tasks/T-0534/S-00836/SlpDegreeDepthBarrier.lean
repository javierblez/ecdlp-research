/-
  Straight-Line-Program (SLP) Algebraic-Circuit Depth and Comparison-Tree
  Barriers for mu_6-Invariant Scalar Predicates on P^1_t (Task T-0534, Direction D-05).

  Core Lean 4 (no external imports, no sorry, no axiom, no native_decide).
  Formalizes:
    1. Polynomial SLP degree bound: polyDeg e <= 2 ^ (polyMultDepth e) and <= 2 ^ (polyMultSize e).
    2. Rational SLP (with +, -, *, /) degree bound: ratDeg e <= 2 ^ (ratDepth e) and <= 2 ^ (ratSize e).
    3. Multiplicative-depth lower bound from K-valued orbit-predicate degree barriers on V_6:
         |V_6| <= K * 2^L  (so L = Omega(log r)).
    4. Exact equality-branching algebraic computation tree tradeoff on V_6:
         |V_6| - h * d_T <= K * d_L  ==>  |V_6| <= h * d_T + K * d_L,
         forcing max(h * d_T, d_L) >= ceil(|V_6| / (K + 1)) = Omega(r).
-/

namespace ECDLP.D05.SlpBarrier

/-- Polynomial straight-line expression over input variable t = x^3. -/
inductive PolySlp where
  | const : PolySlp
  | var   : PolySlp
  | add   : PolySlp -> PolySlp -> PolySlp
  | mul   : PolySlp -> PolySlp -> PolySlp

def polyDeg : PolySlp -> Nat
  | .const => 0
  | .var => 1
  | .add e1 e2 => max (polyDeg e1) (polyDeg e2)
  | .mul e1 e2 => polyDeg e1 + polyDeg e2

def polyMultDepth : PolySlp -> Nat
  | .const => 0
  | .var => 0
  | .add e1 e2 => max (polyMultDepth e1) (polyMultDepth e2)
  | .mul e1 e2 => 1 + max (polyMultDepth e1) (polyMultDepth e2)

def polyMultSize : PolySlp -> Nat
  | .const => 0
  | .var => 0
  | .add e1 e2 => polyMultSize e1 + polyMultSize e2
  | .mul e1 e2 => 1 + polyMultSize e1 + polyMultSize e2

theorem polyMultDepth_le_size (e : PolySlp) : polyMultDepth e <= polyMultSize e := by
  induction e with
  | const => exact Nat.le_refl 0
  | var => exact Nat.le_refl 0
  | add e1 e2 ih1 ih2 =>
    simp only [polyMultDepth, polyMultSize]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_add_right _ _),
                          Nat.le_trans ih2 (Nat.le_add_left _ _)⟩
  | mul e1 e2 ih1 ih2 =>
    simp only [polyMultDepth, polyMultSize]
    have h1 : max (polyMultDepth e1) (polyMultDepth e2) <= polyMultSize e1 + polyMultSize e2 :=
      Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_add_right _ _),
                      Nat.le_trans ih2 (Nat.le_add_left _ _)⟩
    omega

/-- Strassen-style degree-vs-multiplicative-depth bound for polynomial SLPs:
    polyDeg e <= 2 ^ (polyMultDepth e). -/
theorem polyDeg_le_pow_multDepth (e : PolySlp) : polyDeg e <= 2 ^ (polyMultDepth e) := by
  induction e with
  | const => simp [polyDeg, polyMultDepth]
  | var => simp [polyDeg, polyMultDepth]
  | add e1 e2 ih1 ih2 =>
    simp only [polyDeg, polyMultDepth]
    apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans ih1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    · exact Nat.le_trans ih2 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  | mul e1 e2 ih1 ih2 =>
    simp only [polyDeg, polyMultDepth]
    have h1 : polyDeg e1 <= 2 ^ max (polyMultDepth e1) (polyMultDepth e2) :=
      Nat.le_trans ih1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    have h2 : polyDeg e2 <= 2 ^ max (polyMultDepth e1) (polyMultDepth e2) :=
      Nat.le_trans ih2 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    have hpow : 2 ^ (1 + max (polyMultDepth e1) (polyMultDepth e2)) =
                2 ^ max (polyMultDepth e1) (polyMultDepth e2) +
                2 ^ max (polyMultDepth e1) (polyMultDepth e2) := by
      rw [Nat.add_comm, Nat.pow_succ]
      omega
    omega

theorem polyDeg_le_pow_multSize (e : PolySlp) : polyDeg e <= 2 ^ (polyMultSize e) :=
  Nat.le_trans (polyDeg_le_pow_multDepth e)
    (Nat.pow_le_pow_right (by decide) (polyMultDepth_le_size e))

/-- Rational straight-line expression over t = x^3 allowing +, *, and /. -/
inductive RatSlp where
  | const : RatSlp
  | var   : RatSlp
  | add   : RatSlp -> RatSlp -> RatSlp
  | mul   : RatSlp -> RatSlp -> RatSlp
  | div   : RatSlp -> RatSlp -> RatSlp

/-- Conservative rational degree upper bound deg(p/q) = max(deg p, deg q):
    all binary rational operations satisfy deg(e1 op e2) <= deg(e1) + deg(e2). -/
def ratDeg : RatSlp -> Nat
  | .const => 0
  | .var => 1
  | .add e1 e2 => ratDeg e1 + ratDeg e2
  | .mul e1 e2 => ratDeg e1 + ratDeg e2
  | .div e1 e2 => ratDeg e1 + ratDeg e2

def ratDepth : RatSlp -> Nat
  | .const => 0
  | .var => 0
  | .add e1 e2 => 1 + max (ratDepth e1) (ratDepth e2)
  | .mul e1 e2 => 1 + max (ratDepth e1) (ratDepth e2)
  | .div e1 e2 => 1 + max (ratDepth e1) (ratDepth e2)

def ratSize : RatSlp -> Nat
  | .const => 0
  | .var => 0
  | .add e1 e2 => 1 + ratSize e1 + ratSize e2
  | .mul e1 e2 => 1 + ratSize e1 + ratSize e2
  | .div e1 e2 => 1 + ratSize e1 + ratSize e2

theorem ratDepth_le_size (e : RatSlp) : ratDepth e <= ratSize e := by
  induction e with
  | const => exact Nat.le_refl 0
  | var => exact Nat.le_refl 0
  | add e1 e2 ih1 ih2 =>
    simp only [ratDepth, ratSize]
    have h1 : max (ratDepth e1) (ratDepth e2) <= ratSize e1 + ratSize e2 :=
      Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_add_right _ _),
                      Nat.le_trans ih2 (Nat.le_add_left _ _)⟩
    omega
  | mul e1 e2 ih1 ih2 =>
    simp only [ratDepth, ratSize]
    have h1 : max (ratDepth e1) (ratDepth e2) <= ratSize e1 + ratSize e2 :=
      Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_add_right _ _),
                      Nat.le_trans ih2 (Nat.le_add_left _ _)⟩
    omega
  | div e1 e2 ih1 ih2 =>
    simp only [ratDepth, ratSize]
    have h1 : max (ratDepth e1) (ratDepth e2) <= ratSize e1 + ratSize e2 :=
      Nat.max_le.mpr ⟨Nat.le_trans ih1 (Nat.le_add_right _ _),
                      Nat.le_trans ih2 (Nat.le_add_left _ _)⟩
    omega

/-- Rational SLP degree-vs-depth bound: ratDeg e <= 2 ^ (ratDepth e). -/
theorem ratDeg_le_pow_depth (e : RatSlp) : ratDeg e <= 2 ^ (ratDepth e) := by
  induction e with
  | const => simp [ratDeg, ratDepth]
  | var => simp [ratDeg, ratDepth]
  | add e1 e2 ih1 ih2 =>
    simp only [ratDeg, ratDepth]
    have h1 := Nat.le_trans ih1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left (ratDepth e1) (ratDepth e2)))
    have h2 := Nat.le_trans ih2 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right (ratDepth e1) (ratDepth e2)))
    have hpow : 2 ^ (1 + max (ratDepth e1) (ratDepth e2)) =
                2 ^ max (ratDepth e1) (ratDepth e2) + 2 ^ max (ratDepth e1) (ratDepth e2) := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega
  | mul e1 e2 ih1 ih2 =>
    simp only [ratDeg, ratDepth]
    have h1 := Nat.le_trans ih1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left (ratDepth e1) (ratDepth e2)))
    have h2 := Nat.le_trans ih2 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right (ratDepth e1) (ratDepth e2)))
    have hpow : 2 ^ (1 + max (ratDepth e1) (ratDepth e2)) =
                2 ^ max (ratDepth e1) (ratDepth e2) + 2 ^ max (ratDepth e1) (ratDepth e2) := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega
  | div e1 e2 ih1 ih2 =>
    simp only [ratDeg, ratDepth]
    have h1 := Nat.le_trans ih1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left (ratDepth e1) (ratDepth e2)))
    have h2 := Nat.le_trans ih2 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right (ratDepth e1) (ratDepth e2)))
    have hpow : 2 ^ (1 + max (ratDepth e1) (ratDepth e2)) =
                2 ^ max (ratDepth e1) (ratDepth e2) + 2 ^ max (ratDepth e1) (ratDepth e2) := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega

theorem ratDeg_le_pow_size (e : RatSlp) : ratDeg e <= 2 ^ (ratSize e) :=
  Nat.le_trans (ratDeg_le_pow_depth e)
    (Nat.pow_le_pow_right (by decide) (ratDepth_le_size e))

/-- Criterion 2 (Multiplicative-Depth Omega(log r) Lower Bound for K-Valued Orbit Predicates):
    If a rational SLP e computes a K-valued predicate on V_6 of size M (forcing M <= K * ratDeg e),
    then M <= K * 2^(ratDepth e), ruling out any depth L with K * 2^L < M. -/
theorem slp_depth_lower_bound (e : RatSlp) (M K : Nat)
    (hdeg : M <= K * ratDeg e) :
    M <= K * 2 ^ (ratDepth e) :=
  Nat.le_trans hdeg (Nat.mul_le_mul_left K (ratDeg_le_pow_depth e))

/-- Criterion 2 (Equality-Branching Algebraic Computation Tree Tradeoff on V_6):
    Along the all-nonzero path with h tests of degree <= d_T and output leaf degree <= d_L
    computing a K-valued predicate on V_6 (size M):
      M - h * d_T <= K * d_L  ==>  M <= (K + 1) * max(h * d_T, d_L). -/
theorem alg_tree_degree_tradeoff (M K h d_T d_L : Nat)
    (hleaf : M - h * d_T <= K * d_L) :
    M <= (K + 1) * max (h * d_T) d_L := by
  have h1 : h * d_T <= max (h * d_T) d_L := Nat.le_max_left _ _
  have h2 : d_L <= max (h * d_T) d_L := Nat.le_max_right _ _
  have h3 : K * d_L <= K * max (h * d_T) d_L := Nat.mul_le_mul_left K h2
  have h4 : (K + 1) * max (h * d_T) d_L = K * max (h * d_T) d_L + max (h * d_T) d_L := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

end ECDLP.D05.SlpBarrier
