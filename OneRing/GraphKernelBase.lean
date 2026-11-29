import OneRing.GraphKernel
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# The exact three-layer base graph and its reduced-incidence kernel

Vertices and arcs are separate types. This includes zero columns from loops,
parallel arcs, fixed points, and deletion of any one vertex row.
-/

open scoped BigOperators

namespace OneRing

inductive Vertex (V : Type*)
  | J : V → Vertex V
  | K : V → Vertex V
  | L : V → Vertex V
  deriving DecidableEq, Fintype

inductive BaseArc (V : Type*)
  | cap : V → BaseArc V
  | mat : V → BaseArc V
  | dem : V → BaseArc V
  deriving DecidableEq, Fintype

namespace Kernel

attribute [local instance] Classical.propDecidable

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

def vertexEquiv (V : Type*) : Vertex V ≃ V ⊕ (V ⊕ V) where
  toFun
    | .J v => .inl v
    | .K v => .inr (.inl v)
    | .L v => .inr (.inr v)
  invFun
    | .inl v => .J v
    | .inr (.inl v) => .K v
    | .inr (.inr v) => .L v
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; rcases v with v | (v | v) <;> rfl

def arcEquiv (V : Type*) : BaseArc V ≃ V ⊕ (V ⊕ V) where
  toFun
    | .cap v => .inl v
    | .mat v => .inr (.inl v)
    | .dem v => .inr (.inr v)
  invFun
    | .inl v => .cap v
    | .inr (.inl v) => .mat v
    | .inr (.inr v) => .dem v
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; rcases v with v | (v | v) <;> rfl

omit [DecidableEq V] in
lemma sum_baseArc (q : BaseArc V → R) :
    (∑ e, q e) = (∑ v, q (.cap v)) + (∑ v, q (.mat v)) + (∑ v, q (.dem v)) := by
  rw [← (arcEquiv V).symm.sum_comp q]
  simp [arcEquiv, Fintype.sum_sum_type, add_assoc]

omit [DecidableEq V] in
lemma sum_vertex (q : Vertex V → R) :
    (∑ e, q e) = (∑ v, q (.J v)) + (∑ v, q (.K v)) + (∑ v, q (.L v)) := by
  rw [← (vertexEquiv V).symm.sum_comp q]
  simp [vertexEquiv, Fintype.sum_sum_type, add_assoc]

/-- Arc tails exactly as in equation (basearcs). -/
def tail : BaseArc V → Vertex V
  | .cap v => .J v
  | .mat v => .J v
  | .dem v => .K v

/-- Arc heads exactly as in equation (basearcs). -/
def head (f : V → V) : BaseArc V → Vertex V
  | .cap v => .J (f v)
  | .mat v => .K v
  | .dem v => .L v

/-- The paper's incidence convention: +1 at the head, -1 at the tail. -/
def incidence (f : V → V) (v : Vertex V) (e : BaseArc V) : R :=
  (if head f e = v then 1 else 0) - (if tail e = v then 1 else 0)

/-- Full incidence action on a signed vector of base-arc values. -/
def boundary (f : V → V) (x : BaseArc V → R) (v : Vertex V) : R :=
  ∑ e, incidence f v e * x e

lemma boundary_J (f : V → V) (x : BaseArc V → R) (v : V) :
    boundary f x (.J v) = push f (fun u => x (.cap u)) v - x (.cap v) - x (.mat v) := by
  unfold boundary
  rw [sum_baseArc]
  simp [incidence, head, tail, sub_mul, Finset.sum_sub_distrib,
    ite_mul, push, sub_eq_add_neg, add_mul, neg_mul, Finset.sum_add_distrib]

lemma boundary_K (f : V → V) (x : BaseArc V → R) (v : V) :
    boundary f x (.K v) = x (.mat v) - x (.dem v) := by
  unfold boundary
  rw [sum_baseArc]
  simp [incidence, head, tail, sub_mul, Finset.sum_sub_distrib,
    ite_mul, sub_eq_add_neg]

lemma boundary_L (f : V → V) (x : BaseArc V → R) (v : V) :
    boundary f x (.L v) = x (.dem v) := by
  unfold boundary
  rw [sum_baseArc]
  simp [incidence, head, tail, sub_mul, Finset.sum_sub_distrib, ite_mul]

lemma push_sum (f : V → V) (x : V → R) : (∑ v, push f x v) = ∑ v, x v := by
  simpa using sum_push_indicator f x (fun _ => True)

/-- The sum of all incidence rows is zero, including when there are loops. -/
lemma sum_boundary (f : V → V) (x : BaseArc V → R) :
    (∑ v, boundary f x v) = 0 := by
  rw [sum_vertex]
  simp only [boundary_J, boundary_K, boundary_L, Finset.sum_sub_distrib, push_sum]
  ring

/-- Removing any one vertex row does not change the homogeneous kernel. -/
theorem reduced_boundary_iff (f : V → V) (omitted : Vertex V) (x : BaseArc V → R) :
    (∀ v, v ≠ omitted → boundary f x v = 0) ↔ ∀ v, boundary f x v = 0 := by
  constructor
  · intro h
    have hs := sum_boundary f x
    have hsingle : (∑ v, boundary f x v) = boundary f x omitted := by
      apply Finset.sum_eq_single omitted
      · intro v hv hne
        exact h v hne
      · simp
    rw [hsingle] at hs
    intro v
    by_cases hv : v = omitted
    · simpa [hv] using hs
    · exact h v hv
  · intro h v hv
    exact h v

/-- Cycle indicator on the base arcs. Twigs have coefficient zero. -/
noncomputable def cycleVector (f : V → V) : BaseArc V → R
  | .cap v => if v ∈ Function.periodicPts f then 1 else 0
  | .mat _ => 0
  | .dem _ => 0

/-- A full base circulation has zero twig coordinates and a forward-invariant
    capacity vector. This is a direct calculation, not a graph-kernel premise. -/
theorem boundary_zero_iff (f : V → V) (x : BaseArc V → R) :
    (∀ v, boundary f x v = 0) ↔
      (∀ v, x (.mat v) = 0) ∧ (∀ v, x (.dem v) = 0) ∧
      (∀ v, push f (fun u => x (.cap u)) v = x (.cap v)) := by
  constructor
  · intro h
    have hd : ∀ v, x (.dem v) = 0 := fun v => by simpa [boundary_L] using h (.L v)
    have hm : ∀ v, x (.mat v) = 0 := fun v => by simpa [boundary_K, hd] using h (.K v)
    refine ⟨hm, hd, ?_⟩
    intro v
    have hj := h (.J v)
    rw [boundary_J, hm, sub_zero, sub_eq_zero] at hj
    exact hj
  · rintro ⟨hm, hd, hc⟩ v
    cases v with
    | J v => simp [boundary_J, hc, hm]
    | K v => simp [boundary_K, hm, hd]
    | L v => simp [boundary_L, hd]

/-- The full base-incidence kernel is generated by its nonnegative cycle
    indicator. The only graph assumption is ordinary weak connectivity of f. -/
theorem base_kernel_iff [Nonempty V]
    (f : V → V) (connected : ∀ u v, SameComponent f u v) (x : BaseArc V → R) :
    (∀ v, boundary f x v = 0) ↔
      ∃ c : R, ∀ e, x e = c * cycleVector f e := by
  classical
  rw [boundary_zero_iff]
  constructor
  · rintro ⟨hm, hd, hc⟩
    obtain ⟨c, hc'⟩ := (functional_kernel_iff f connected (fun v => x (.cap v))).mp hc
    refine ⟨c, ?_⟩
    intro e
    cases e with
    | cap v => simpa [cycleVector, mul_ite] using hc' v
    | mat v => simp [cycleVector, hm]
    | dem v => simp [cycleVector, hd]
  · rintro ⟨c, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v
      simpa [cycleVector] using hc (.mat v)
    · intro v
      simpa [cycleVector] using hc (.dem v)
    · apply (functional_kernel_iff f connected (fun v => x (.cap v))).mpr
      refine ⟨c, ?_⟩
      intro v
      simpa [cycleVector, mul_ite] using hc (.cap v)

/-- The paper's reduced incidence matrix, with one arbitrary row removed. -/
def reducedIncidence (f : V → V) (omitted : Vertex V) :
    Matrix {v : Vertex V // v ≠ omitted} (BaseArc V) R :=
  fun v e => incidence f v.val e

/-- Exact matrix form of the central graph-kernel theorem for the functional
    base used in the paper. No kernel identity or cycle decomposition is assumed. -/
theorem reducedIncidence_kernel_iff [Nonempty V]
    (f : V → V) (connected : ∀ u v, SameComponent f u v)
    (omitted : Vertex V) (x : BaseArc V → R) :
    Matrix.mulVec (reducedIncidence f omitted) x = 0 ↔
      ∃ c : R, ∀ e, x e = c * cycleVector f e := by
  rw [← base_kernel_iff f connected x, ← reduced_boundary_iff f omitted x]
  constructor
  · intro h v hv
    exact congrFun h ⟨v, hv⟩
  · intro h
    funext v
    exact h v.val v.property

end Kernel
end OneRing

namespace OneRing.Kernel

attribute [local instance] Classical.propDecidable

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

omit [Fintype V] [DecidableEq V] in
/-- Every cycle-vector coordinate is literally zero or one. -/
theorem cycleVector_binary (f : V → V) (e : BaseArc V) :
    cycleVector (R := R) f e = 0 ∨ cycleVector (R := R) f e = 1 := by
  cases e with
  | cap v =>
    by_cases hv : v ∈ Function.periodicPts f <;> simp [cycleVector, hv]
  | mat v => simp [cycleVector]
  | dem v => simp [cycleVector]

omit [DecidableEq V] in
/-- A nonempty functional graph supplies a cycle coordinate with value one.
    This proves nonvacuity of the scalar cycle direction. -/
theorem exists_cycleVector_one [Nonempty V] (f : V → V) :
    ∃ v : V, v ∈ Function.periodicPts f ∧ cycleVector (R := R) f (.cap v) = 1 := by
  classical
  obtain ⟨v, _, hv⟩ := exists_reachable_periodic f (Classical.arbitrary V)
  exact ⟨v, hv, by simp [cycleVector, hv]⟩

omit [Fintype V] [DecidableEq V] in
/-- Nonnegativity used in the integer-feasibility reconstruction. -/
theorem cycleVector_nonneg (f : V → V) (e : BaseArc V) :
    0 ≤ cycleVector (R := ℝ) f e := by
  rcases cycleVector_binary (R := ℝ) f e with h | h <;> simp [h]

end OneRing.Kernel
