import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Finite polyhedra: active rows and extreme optimal points

These results supply the geometric part of the bounded-flow integrality
argument in v1.32, Lemma 4.1. No integral optimum or tight basis is assumed.
The proof constructs a feasible two-sided perturbation whenever the active
rows have a nontrivial null direction.
-/

namespace OneRing

open Set Matrix
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Finite simultaneous non-strict linear inequalities. -/
def polyhedron (A : Matrix I J ℝ) (b : I → ℝ) : Set (J → ℝ) :=
  {x | ∀ i, (A *ᵥ x) i ≤ b i}

lemma finite_positive_lower_bound (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ d i := by
  classical
  have aux (s : Finset I) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ d i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨ε, hε, hs⟩ := ih
      refine ⟨min ε (d a), lt_min hε (hd a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs i hi)
  obtain ⟨ε, hε, hs⟩ := aux Finset.univ
  exact ⟨ε, hε, fun i => hs i (Finset.mem_univ i)⟩

/-- A direction annihilating all active rows at an extreme point is zero.
This includes empty index types and does not assume boundedness. -/
theorem extreme_active_direction_eq_zero (A : Matrix I J ℝ) (b : I → ℝ)
    (x : J → ℝ) (hx : x ∈ (polyhedron A b).extremePoints ℝ)
    (d : J → ℝ)
    (hd : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ d) i = 0) : d = 0 := by
  classical
  let δ : I → ℝ := fun i =>
    if (A *ᵥ x) i = b i then 1
    else (b i - (A *ᵥ x) i) / (|(A *ᵥ d) i| + 1)
  have hδ : ∀ i, 0 < δ i := by
    intro i
    dsimp [δ]
    split_ifs with hi
    · norm_num
    · exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx.1 i) hi))
        (by positivity)
  obtain ⟨ε, hε, hεδ⟩ := finite_positive_lower_bound δ hδ
  have hstep (i : I) : ε * |(A *ᵥ d) i| ≤ b i - (A *ᵥ x) i := by
    by_cases hi : (A *ᵥ x) i = b i
    · simp [hd i hi, hi]
    · have ht := hεδ i
      simp only [δ, hi, ↓reduceIte] at ht
      have hp : 0 < |(A *ᵥ d) i| + 1 := by positivity
      have hm := (le_div_iff₀ hp).mp ht
      nlinarith
  have hy : x + ε • d ∈ polyhedron A b := by
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (A *ᵥ x) i + ε * (A *ᵥ d) i ≤ b i
    nlinarith [hstep i, le_abs_self ((A *ᵥ d) i)]
  have hz : x - ε • d ∈ polyhedron A b := by
    intro i
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    change (A *ᵥ x) i - ε * (A *ᵥ d) i ≤ b i
    nlinarith [hstep i, neg_le_abs ((A *ᵥ d) i)]
  have hseg : x ∈ openSegment ℝ (x + ε • d) (x - ε • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq := (hx.2 hy hz hseg).1
  have hzero : ε • d = (0 : J → ℝ) := by
    exact add_left_cancel (heq.trans (add_zero x).symm)
  exact (smul_eq_zero.mp hzero).resolve_left hε.ne'

/-- At an extreme point, the linear map formed from its active rows is injective. -/
theorem extreme_active_injective (A : Matrix I J ℝ) (b : I → ℝ)
    (x : J → ℝ) (hx : x ∈ (polyhedron A b).extremePoints ℝ) :
    Function.Injective (A.submatrix
      (fun i : {i // (A *ᵥ x) i = b i} => i.1) id).mulVec := by
  classical
  intro u v huv
  apply sub_eq_zero.mp
  apply extreme_active_direction_eq_zero A b x hx (u - v)
  intro i hi
  have he := congrFun huv ⟨i, hi⟩
  change (A *ᵥ u) i = (A *ᵥ v) i at he
  simp [Matrix.mulVec_sub, he]

/-- Every extreme point is cut out by a square nonsingular family of tight rows.
The rows are selected from the original inequalities, with no repeated rows. -/
theorem extreme_has_tight_basis (A : Matrix I J ℝ) (b : I → ℝ)
    [DecidableEq J] (x : J → ℝ)
    (hx : x ∈ (polyhedron A b).extremePoints ℝ) :
    ∃ r : J → I, Function.Injective r ∧
      (A.submatrix r id).det ≠ 0 ∧ ∀ j, (A *ᵥ x) (r j) = b (r j) := by
  classical
  let Active := {i // (A *ᵥ x) i = b i}
  let M : Matrix Active J ℝ := A.submatrix Subtype.val id
  have hMi : Function.Injective M.mulVec := extreme_active_injective A b x hx
  have hspan : Submodule.span ℝ (Set.range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row]
    exact LinearMap.finrank_range_of_inj hMi
  let B := Basis.ofSpan (show ⊤ ≤ Submodule.span ℝ (Set.range M.row) from hspan.ge)
  let e := B.indexEquiv (Pi.basisFun ℝ J)
  let C : Basis J ℝ (J → ℝ) := B.reindex e
  have hc : ∀ j, ∃ i : Active, M.row i = C j := by
    intro j
    apply Basis.ofSpan_subset (show ⊤ ≤ Submodule.span ℝ (Set.range M.row) from hspan.ge)
    exact ⟨e.symm j, by simp [C, B]⟩
  choose r hr using hc
  have hmat : (A.submatrix (fun j => (r j).1) id).row = C := by
    funext j
    exact hr j
  have hdet : (A.submatrix (fun j => (r j).1) id).det ≠ 0 := by
    have hli : LinearIndependent ℝ (A.submatrix (fun j => (r j).1) id).row := by
      rw [hmat]
      exact C.linearIndependent
    exact (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)))
  refine ⟨fun j => (r j).1, ?_, hdet, fun j => (r j).2⟩
  intro j k hjk
  apply C.injective
  rw [← hr j, ← hr k]
  exact congrArg M.row (Subtype.ext hjk)

/-- A real linear objective on a nonempty compact feasible set has an
extreme minimizer. This is a theorem, not an optimizer hypothesis. -/
theorem compact_extreme_minimizer (P : Set (J → ℝ))
    (hP : IsCompact P) (hne : P.Nonempty) (c : (J → ℝ) →L[ℝ] ℝ) :
    ∃ x, x ∈ P.extremePoints ℝ ∧ ∀ y ∈ P, c x ≤ c y := by
  let F := (-c).toExposed P
  have hF : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨x₀, hx₀, hmax⟩ := hP.exists_isMaxOn hne (-c).continuous.continuousOn
  have hneF : F.Nonempty := ⟨x₀, hx₀, hmax⟩
  obtain ⟨x, hx⟩ := (hF.isCompact hP).extremePoints_nonempty hneF
  refine ⟨x, hF.isExtreme.extremePoints_subset_extremePoints hx, ?_⟩
  intro y hy
  have h := hx.1.2 y hy
  simpa only [ContinuousLinearMap.neg_apply, neg_le_neg_iff] using h

#print axioms extreme_active_direction_eq_zero
#print axioms extreme_has_tight_basis
#print axioms compact_extreme_minimizer

end OneRing
