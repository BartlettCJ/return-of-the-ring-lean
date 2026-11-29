import OneRing.Polytope
import OneRing.FlowInteger

/-!
# Integer vertices and integer optima for bounded TU systems

The extremality-to-tight-basis implication and the adjugate integrality
argument are both proved in this development. Integer feasibility and
integer optimality are conclusions, not assumed solver certificates.
-/

namespace OneRing

open Matrix Set
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Every extreme point of an integer TU inequality system is integral. -/
theorem tu_extreme_integral (A : Matrix I J ℤ) (b : I → ℤ)
    (hA : A.IsTotallyUnimodular) (x : J → ℝ)
    (hx : x ∈ (polyhedron (A.map (fun z : ℤ => (z : ℝ)))
      (fun i => (b i : ℝ))).extremePoints ℝ) :
    ∃ z : J → ℤ, ∀ j, (z j : ℝ) = x j := by
  obtain ⟨r, _, hdet, ht⟩ := extreme_has_tight_basis
    (A.map (fun z : ℤ => (z : ℝ))) (fun i => (b i : ℝ)) x hx
  have hn : (A.submatrix r id).det ≠ 0 := by
    intro hz
    apply hdet
    change ((A.submatrix r id).map (fun z : ℤ => (z : ℝ))).det = 0
    rw [← Int.cast_det, hz, Int.cast_zero]
  exact Flow.integer_of_tight_subsystem A b x hA r hn ht

/-- Full integer-optimum theorem for a nonempty compact integer TU system.
Compactness is later proved from the explicit finite box in bounded flows. -/
theorem compact_tu_integer_minimizer (A : Matrix I J ℤ) (b : I → ℤ)
    (hA : A.IsTotallyUnimodular)
    (hcompact : IsCompact (polyhedron (A.map (fun z : ℤ => (z : ℝ)))
      (fun i => (b i : ℝ))))
    (hne : (polyhedron (A.map (fun z : ℤ => (z : ℝ)))
      (fun i => (b i : ℝ))).Nonempty)
    (c : (J → ℝ) →L[ℝ] ℝ) :
    ∃ z : J → ℤ,
      (fun j => (z j : ℝ)) ∈ polyhedron (A.map (fun z : ℤ => (z : ℝ)))
        (fun i => (b i : ℝ)) ∧
      ∀ x ∈ polyhedron (A.map (fun z : ℤ => (z : ℝ)))
        (fun i => (b i : ℝ)), c (fun j => (z j : ℝ)) ≤ c x := by
  obtain ⟨x, hx, hmin⟩ := compact_extreme_minimizer _ hcompact hne c
  obtain ⟨z, hz⟩ := tu_extreme_integral A b hA x hx
  have heq : (fun j => (z j : ℝ)) = x := funext hz
  refine ⟨z, ?_, ?_⟩
  · simpa only [heq] using hx.1
  · simpa only [heq] using hmin

#print axioms tu_extreme_integral
#print axioms compact_tu_integer_minimizer

end OneRing
