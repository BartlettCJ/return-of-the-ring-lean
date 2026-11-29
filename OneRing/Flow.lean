import OneRing.FlowConstraints
import OneRing.PolytopeInteger

/-!
# Full standard bounded-flow integrality (v1.32 Lemma `lem:flow`)

All finite real bounded flows with integer balances and integer bounds
have integer vertices and integer optima.  The incidence-matrix hypothesis
is proved from concrete graph endpoints.  Neither existence of an integral
optimum nor existence of a tight basis is assumed.
-/
namespace OneRing.Flow
open Matrix Set
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
/-- Exact equality between flow constraints and their TU polyhedron. -/
theorem boundedFlow_eq_polyhedron (H : Matrix V E ℤ) (d : V → ℤ) (l u : E → ℤ) :
    boundedFlowSet H d l u =
      OneRing.polyhedron ((flowConstraintMatrix H).map (fun z : ℤ => (z : ℝ)))
        (fun r => (flowConstraintRhs d l u r : ℝ)) := by
  ext x
  exact boundedFlow_iff_inequalities H d l u x

/-- Every real extreme point of a bounded integer TU flow system is integral. -/
theorem bounded_flow_extreme_integral (H : Matrix V E ℤ)
    (d : V → ℤ) (l u : E → ℤ) (hH : H.IsTotallyUnimodular) (x : E → ℝ)
    (hx : x ∈ (boundedFlowSet H d l u).extremePoints ℝ) :
    ∃ z : E → ℤ, ∀ e, (z e : ℝ) = x e := by
  rw [boundedFlow_eq_polyhedron] at hx
  exact OneRing.tu_extreme_integral (flowConstraintMatrix H)
    (flowConstraintRhs d l u) (flowConstraintMatrix_totallyUnimodular H hH) x hx

/-- Full bounded TU flow integrality, including optimality for every real
continuous linear objective. In finite dimension all linear objectives
are continuous. Integer lower bounds may be negative. -/
theorem bounded_flow_integer_minimizer (H : Matrix V E ℤ)
    (d : V → ℤ) (l u : E → ℤ) (hH : H.IsTotallyUnimodular)
    (hne : (boundedFlowSet H d l u).Nonempty) (c : (E → ℝ) →L[ℝ] ℝ) :
    ∃ z : E → ℤ, H *ᵥ z = d ∧
      (∀ e, l e ≤ z e ∧ z e ≤ u e) ∧
      ∀ x ∈ boundedFlowSet H d l u, c (fun e => (z e : ℝ)) ≤ c x := by
  have hcomp := boundedFlowSet_isCompact H d l u
  rw [boundedFlow_eq_polyhedron] at hcomp hne
  obtain ⟨z, hz, hopt⟩ := OneRing.compact_tu_integer_minimizer
    (flowConstraintMatrix H) (flowConstraintRhs d l u)
    (flowConstraintMatrix_totallyUnimodular H hH) hcomp hne c
  rw [← boundedFlow_eq_polyhedron] at hz hopt
  obtain ⟨hbal, hbox⟩ := hz
  refine ⟨z, ?_, ?_, hopt⟩
  · ext v
    have hb := hbal v
    change ∑ e, (H v e : ℝ) * (z e : ℝ) = (d v : ℝ) at hb
    change ∑ e, H v e * z e = d v
    exact_mod_cast hb
  · intro e
    have he := hbox e
    change (l e : ℝ) ≤ (z e : ℝ) ∧ (z e : ℝ) ≤ (u e : ℝ) at he
    exact_mod_cast he

/-- Concrete incidence-matrix form of the paper's standard flow lemma.
This allows loops, parallel columns, empty graphs and negative integer bounds. -/
theorem incidence_flow_integer_minimizer [DecidableEq V] (tail head : E → V)
    (d : V → ℤ) (l u : E → ℤ)
    (hne : (boundedFlowSet (incidence tail head) d l u).Nonempty)
    (c : (E → ℝ) →L[ℝ] ℝ) :
    ∃ z : E → ℤ, incidence tail head *ᵥ z = d ∧
      (∀ e, l e ≤ z e ∧ z e ≤ u e) ∧
      ∀ x ∈ boundedFlowSet (incidence tail head) d l u,
        c (fun e => (z e : ℝ)) ≤ c x :=
  bounded_flow_integer_minimizer (incidence tail head) d l u
    (incidence_totallyUnimodular tail head) hne c

omit [Fintype V] in
/-- Reduced incidence matrices satisfy the same full bounded-flow theorem. -/
theorem reduced_incidence_flow_integer_minimizer {W : Type*} [Fintype W]
    [DecidableEq V] (tail head : E → V) (rows : W → V)
    (d : W → ℤ) (l u : E → ℤ)
    (hne : (boundedFlowSet ((incidence tail head).submatrix rows id) d l u).Nonempty)
    (c : (E → ℝ) →L[ℝ] ℝ) :
    ∃ z : E → ℤ, (incidence tail head).submatrix rows id *ᵥ z = d ∧
      (∀ e, l e ≤ z e ∧ z e ≤ u e) ∧
      ∀ x ∈ boundedFlowSet ((incidence tail head).submatrix rows id) d l u,
        c (fun e => (z e : ℝ)) ≤ c x :=
  bounded_flow_integer_minimizer ((incidence tail head).submatrix rows id) d l u
    (reducedIncidence_totallyUnimodular tail head rows) hne c

/-- Any coefficient vector is realized as a continuous linear objective. -/
noncomputable def flowCost (c : E → ℝ) : (E → ℝ) →L[ℝ] ℝ :=
  ∑ e, c e • ContinuousLinearMap.proj e

omit [DecidableEq E] in
@[simp] lemma flowCost_apply (c x : E → ℝ) : flowCost c x = ∑ e, c e * x e := by
  simp [flowCost]

/-- Explicit coefficient-vector version; no continuity condition on the
objective is an extra mathematical hypothesis. -/
theorem bounded_flow_integer_minimizer_cost (H : Matrix V E ℤ)
    (d : V → ℤ) (l u : E → ℤ) (hH : H.IsTotallyUnimodular)
    (hne : (boundedFlowSet H d l u).Nonempty) (c : E → ℝ) :
    ∃ z : E → ℤ, H *ᵥ z = d ∧
      (∀ e, l e ≤ z e ∧ z e ≤ u e) ∧
      ∀ x ∈ boundedFlowSet H d l u,
        (∑ e, c e * (z e : ℝ)) ≤ ∑ e, c e * x e := by
  simpa only [flowCost_apply] using
    bounded_flow_integer_minimizer H d l u hH hne (flowCost c)

#print axioms bounded_flow_extreme_integral
#print axioms bounded_flow_integer_minimizer
#print axioms incidence_flow_integer_minimizer
#print axioms reduced_incidence_flow_integer_minimizer
#print axioms bounded_flow_integer_minimizer_cost

end OneRing.Flow
