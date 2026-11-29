import OneRing.GraphKernelBase
import OneRing.Core
import Mathlib.Tactic.Linarith

/-!
# The full finite signed-walk matrix identity

This is the actual matrix A of the paper, not only a potential identity.
Every horizon T, repeated orbit visits, fixed points, zero coordinates and
arbitrary incoming trees are included.
-/

open scoped BigOperators
open Function

namespace OneRing

inductive ExtraArc (V : Type*)
  | g : V → ExtraArc V
  | h : V → ExtraArc V
  deriving DecidableEq, Fintype

namespace Representation

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

def extraEquiv (V : Type*) : ExtraArc V ≃ V ⊕ V where
  toFun | .g v => .inl v | .h v => .inr v
  invFun | .inl v => .g v | .inr v => .h v
  left_inv := by intro e; cases e <;> rfl
  right_inv := by intro e; cases e <;> rfl

omit [DecidableEq V] in
lemma sum_extraArc (q : ExtraArc V → R) :
    (∑ e, q e) = (∑ v, q (.g v)) + (∑ v, q (.h v)) := by
  rw [← (extraEquiv V).symm.sum_comp q]
  simp [extraEquiv, Fintype.sum_sum_type]

/-- The g,h coordinate vector is exactly a pair of vectors indexed by V. -/
def pack (g h : V → R) : ExtraArc V → R
  | .g v => g v
  | .h v => h v

/-- Full integer matrix of capacity, matching and demand rows. Its coefficients
    can also be interpreted in any commutative ring through the natural casts. -/
def A (f : V → V) (T : ℕ) : Matrix (BaseArc V) (ExtraArc V) R
  | .cap u, .g v => if v = u then 1 else 0
  | .cap u, .h v => (visits f T u v : R)
  | .mat u, .g v => (if f v = u then 1 else 0) - (if v = u then 1 else 0)
  | .mat u, .h v => -(if v = u then 1 else 0)
  | .dem u, .g v => -(if v = u then 1 else 0)
  | .dem u, .h v => -(if v = u then 1 else 0)

/-- Row budget b=(m,0,-a), retaining the paper's named row order. -/
def budget (a m : V → R) : BaseArc V → R
  | .cap v => m v
  | .mat _ => 0
  | .dem v => -a v

def extraTail : ExtraArc V → Vertex V
  | .g v => .L v
  | .h v => .L v

def extraHead (f : V → V) (T : ℕ) : ExtraArc V → Vertex V
  | .g v => .K (f v)
  | .h v => .J (f^[T + 1] v)

/-- Actual incidence matrix of the 2q extra arcs. -/
def D (f : V → V) (T : ℕ) : Matrix (Vertex V) (ExtraArc V) R :=
  fun w e => (if extraHead f T e = w then 1 else 0) -
    (if extraTail e = w then 1 else 0)

/-- Its reduction uses the same deleted vertex as the base matrix. -/
def reducedD (f : V → V) (T : ℕ) (omitted : Vertex V) :
    Matrix {w : Vertex V // w ≠ omitted} (ExtraArc V) R :=
  fun w e => D f T w.val e

omit [Fintype V] in
lemma visits_cast (f : V → V) (T : ℕ) (u v : V) :
    (visits f T u v : R) =
      ∑ j ∈ Finset.range (T + 1), if f^[j] v = u then 1 else 0 := by
  simp [visits]

/-- The two independently introduced push-forward definitions coincide. -/
lemma kernel_push_eq (f : V → V) (x : V → R) (v : V) :
    Kernel.push f x v = OneRing.push f x v := rfl

lemma push_delta (f : V → V) (v y : V) (c : R) :
    Kernel.push f (fun u => if v = u then c else 0) y =
      if f v = y then c else 0 := by
  unfold Kernel.push
  rw [Finset.sum_eq_single v]
  · simp
  · intro u hu huv
    simp [Ne.symm huv]
  · simp

lemma push_finset_sum {I : Type*} (f : V → V) (s : Finset I)
    (x : I → V → R) (v : V) :
    Kernel.push f (fun u => ∑ i ∈ s, x i u) v =
      ∑ i ∈ s, Kernel.push f (x i) v := by
  unfold Kernel.push
  have h : ∀ u, (if f u = v then ∑ i ∈ s, x i u else 0) =
      ∑ i ∈ s, if f u = v then x i u else 0 := by
    intro u
    by_cases hu : f u = v <;> simp [hu]
  simp_rw [h]
  exact Finset.sum_comm

/-- Full vector occupation balance, including every repeated traversal. -/
theorem orbit_column_balance (f : V → V) (T : ℕ) (v y : V) :
    Kernel.push f (fun u => (visits f T u v : R)) y - (visits f T y v : R) =
      (if f^[T + 1] v = y then 1 else 0) - (if v = y then 1 else 0) := by
  simp_rw [visits_cast]
  rw [push_finset_sum]
  simp_rw [push_delta]
  rw [← Finset.sum_sub_distrib]
  simpa only [iterate_zero, id_eq, iterate_succ_apply'] using
    (Finset.sum_range_sub (fun j => if f^[j] v = y then (1 : R) else 0) (T + 1))

/-- Each complete column, viewed as a vector of signed base-arc traversals,
    has exactly the boundary of its specified extra arc. -/
theorem column_boundary (f : V → V) (T : ℕ) (e : ExtraArc V) (w : Vertex V) :
    Kernel.boundary f (fun b => A (R := R) f T b e) w = D f T w e := by
  cases e with
  | g v =>
    cases w with
    | J y =>
      rw [Kernel.boundary_J]
      simp only [A]
      rw [push_delta]
      simp only [D, extraHead, extraTail, Vertex.K.injEq, Vertex.L.injEq]
      simp
    | K y => simp [Kernel.boundary_K, A, D, extraHead, extraTail]
    | L y => simp [Kernel.boundary_L, A, D, extraHead, extraTail]
  | h v =>
    cases w with
    | J y =>
      rw [Kernel.boundary_J]
      simp only [A]
      rw [orbit_column_balance]
      simp [D, extraHead, extraTail]
    | K y => simp [Kernel.boundary_K, A, D, extraHead, extraTail]
    | L y => simp [Kernel.boundary_L, A, D, extraHead, extraTail]

/-- The paper's full finite matrix identity BA=D, with the same arbitrary
    deleted row on both sides. -/
theorem reducedIncidence_mul_A (f : V → V) (T : ℕ) (omitted : Vertex V) :
    (Kernel.reducedIncidence (R := R) f omitted) * (A f T) = reducedD f T omitted := by
  ext w e
  exact column_boundary f T e w.val

lemma visits_mul_sum (f : V → V) (T : ℕ) (h : V → R) (v : V) :
    (∑ u, (visits f T v u : R) * h u) = orbitSum f T h v := by
  simp_rw [visits_cast, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [OneRing.push, orbitSum, ite_mul]

/-- Capacity rows really evaluate to g + K_T h. -/
theorem A_mulVec_cap (f : V → V) (T : ℕ) (g h : V → R) (v : V) :
    Matrix.mulVec (A f T) (pack g h) (.cap v) = g v + orbitSum f T h v := by
  change (∑ e, A f T (.cap v) e * pack g h e) = _
  rw [sum_extraArc]
  simp only [A, pack]
  rw [visits_mul_sum]
  simp [ite_mul]

/-- Matching rows really evaluate to P g - g - h. -/
theorem A_mulVec_mat (f : V → V) (T : ℕ) (g h : V → R) (v : V) :
    Matrix.mulVec (A f T) (pack g h) (.mat v) = OneRing.push f g v - g v - h v := by
  change (∑ e, A f T (.mat v) e * pack g h e) = _
  rw [sum_extraArc]
  simp [A, pack, OneRing.push, sub_mul, ite_mul, Finset.sum_sub_distrib,
    neg_mul, sub_eq_add_neg, add_mul, Finset.sum_add_distrib]

/-- Demand rows really evaluate to -g-h. -/
theorem A_mulVec_dem (f : V → V) (T : ℕ) (g h : V → R) (v : V) :
    Matrix.mulVec (A f T) (pack g h) (.dem v) = -g v - h v := by
  change (∑ e, A f T (.dem v) e * pack g h e) = _
  rw [sum_extraArc]
  simp [A, pack, ite_mul, neg_mul, sub_eq_add_neg]

end Representation
end OneRing

namespace OneRing.Representation

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Packing loses no variables: every 2q-vector has exactly one g,h pair. -/
theorem pack_eta {R : Type*} (x : ExtraArc V → R) :
    pack (fun v => x (.g v)) (fun v => x (.h v)) = x := by
  funext e
  cases e <;> rfl

/-- Matrix and direct certificate formulations have exactly the same three
    inequality families and both retain nonnegativity as explicit premises. -/
theorem coreCertificate_iff_matrix (f : V → V) (T : ℕ) (a m g h : V → ℝ) :
    CoreCertificate f T a m g h ↔
      (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ h v) ∧
      (∀ e, Matrix.mulVec (A f T) (pack g h) e ≤ budget a m e) := by
  constructor
  · rintro ⟨hg, hh, hdem, hmat, hcap⟩
    refine ⟨hg, hh, ?_⟩
    intro e
    cases e with
    | cap v => simpa [A_mulVec_cap, budget] using hcap v
    | mat v =>
      rw [A_mulVec_mat, budget]
      linarith [hmat v]
    | dem v =>
      rw [A_mulVec_dem, budget]
      linarith [hdem v]
  · rintro ⟨hg, hh, he⟩
    refine ⟨hg, hh, ?_, ?_, ?_⟩
    · intro v
      have hd := he (.dem v)
      rw [A_mulVec_dem, budget] at hd
      linarith
    · intro v
      have hm := he (.mat v)
      rw [A_mulVec_mat, budget] at hm
      linarith
    · intro v
      simpa [A_mulVec_cap, budget] using he (.cap v)

lemma push_nonnegative (f : V → V) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (y : V) :
    0 ≤ OneRing.push f x y := by
  apply Finset.sum_nonneg
  intro v hv
  by_cases hfv : f v = y <;> simp [hfv, hx]

lemma orbitSum_nonnegative (f : V → V) (T : ℕ) (h : V → ℝ)
    (hh : ∀ v, 0 ≤ h v) (y : V) : 0 ≤ orbitSum f T h y := by
  apply Finset.sum_nonneg
  intro j hj
  exact push_nonnegative (f^[j]) h hh y

lemma le_orbitSum (f : V → V) (T : ℕ) (h : V → ℝ)
    (hh : ∀ v, 0 ≤ h v) (y : V) : h y ≤ orbitSum f T h y := by
  have hs := Finset.single_le_sum
    (s := Finset.range (T + 1))
    (f := fun j => OneRing.push (f^[j]) h y)
    (fun j _ => push_nonnegative (f^[j]) h hh y)
    (show 0 ∈ Finset.range (T + 1) by simp)
  simpa [OneRing.push, orbitSum] using hs

/-- Every actual feasible point fits the componentwise inventory bounds;
    no separate boundedness premise is being imposed on the certificate. -/
theorem certificate_coordinate_bounds (f : V → V) (T : ℕ) (a m g h : V → ℝ)
    (hc : CoreCertificate f T a m g h) :
    ∀ v, 0 ≤ g v ∧ 0 ≤ h v ∧ g v + h v ≤ m v ∧ g v ≤ m v ∧ h v ≤ m v := by
  rcases hc with ⟨hg, hh, _, _, hcap⟩
  intro v
  have hKh := le_orbitSum f T h hh v
  have hgv := hg v
  have hhv := hh v
  have hcv := hcap v
  refine ⟨hgv, hhv, ?_, ?_, ?_⟩ <;> linarith

/-- All three canonical slacks are between zero and the corresponding m_v.
    This proves, rather than assumes, the finite slack bounds in thm:forced. -/
theorem canonical_slack_bounds (f : V → V) (T : ℕ) (a m g h : V → ℝ)
    (ha : ∀ v, 0 ≤ a v) (hc : CoreCertificate f T a m g h) :
    (∀ v, 0 ≤ m v - g v - orbitSum f T h v ∧
      m v - g v - orbitSum f T h v ≤ m v) ∧
    (∀ v, 0 ≤ g v + h v - OneRing.push f g v ∧
      g v + h v - OneRing.push f g v ≤ m v) ∧
    (∀ v, 0 ≤ g v + h v - a v ∧ g v + h v - a v ≤ m v) := by
  have hbounds := certificate_coordinate_bounds f T a m g h hc
  rcases hc with ⟨hg, hh, hdem, hmat, hcap⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hkh := orbitSum_nonnegative f T h hh v
    have hgv := hg v
    have hcv := hcap v
    constructor <;> linarith
  · intro v
    have hpg := push_nonnegative f g hg v
    have hmv := hmat v
    have hb := (hbounds v).2.2.1
    constructor <;> linarith
  · intro v
    have hav := ha v
    have hdv := hdem v
    have hb := (hbounds v).2.2.1
    constructor <;> linarith

omit [DecidableEq V] in
/-- Exact network size: the finite base has 3q vertices and 3q arcs. -/
theorem base_counts : Fintype.card (Vertex V) = 3 * Fintype.card V ∧
    Fintype.card (BaseArc V) = 3 * Fintype.card V := by
  constructor
  · rw [Fintype.card_congr (Kernel.vertexEquiv V)]
    simp [Fintype.card_sum]
    omega
  · rw [Fintype.card_congr (Kernel.arcEquiv V)]
    simp [Fintype.card_sum]
    omega

omit [DecidableEq V] in
/-- Adding g and h arcs gives the stated 5q bounded-flow variables. -/
theorem flow_arc_count :
    Fintype.card (ExtraArc V ⊕ BaseArc V) = 5 * Fintype.card V := by
  rw [Fintype.card_sum, (base_counts (V := V)).2,
    Fintype.card_congr (extraEquiv V)]
  simp [Fintype.card_sum]
  omega

end OneRing.Representation
