import OneRing.Flow
import OneRing.Baseline.Reconstruction

/-!
# The integer-box reduction on a one-dimensional nonnegative kernel

This file implements the cost-threshold argument of v1.32, Lemma 4.2.
The graph kernel is supplied by the separate proved graph-kernel theorem;
integral bounded-flow optimality is supplied by the proved TU development.
The original reconstruction proof is imported unchanged.
-/

namespace OneRing.Box

open Matrix Set
open scoped BigOperators

variable {E J : Type} [Fintype E] [Fintype J]

def realMatrix (A : Matrix E J ℤ) : Matrix E J ℝ := A.map (Int.castRingHom ℝ)
def realVector {S : Type*} (v : S → ℤ) : S → ℝ := fun s => (v s : ℝ)

/-- Coordinate box plus the actual original inequalities. -/
def Feasible (A : Matrix E J ℤ) (b : E → ℤ) (l u : J → ℤ) (x : J → ℝ) : Prop :=
  (∀ j, (l j : ℝ) ≤ x j ∧ x j ≤ (u j : ℝ)) ∧
  ∀ e, (realMatrix A *ᵥ x) e ≤ (b e : ℝ)

/-- The exact row minimum on an integer box, computed by endpoint choice. -/
def rowMinimum (A : Matrix E J ℤ) (l u : J → ℤ) (e : E) : ℤ :=
  ∑ j, min (A e j * l j) (A e j * u j)

omit [Fintype E] in
theorem rowMinimum_le (A : Matrix E J ℤ) (l u : J → ℤ) (x : J → ℝ)
    (hx : ∀ j, (l j : ℝ) ≤ x j ∧ x j ≤ (u j : ℝ)) (e : E) :
    (rowMinimum A l u e : ℝ) ≤ (realMatrix A *ᵥ x) e := by
  simp only [rowMinimum, Int.cast_sum, Int.cast_min, Int.cast_mul,
    Matrix.mulVec, dotProduct, realMatrix, Matrix.map_apply, Int.coe_castRingHom]
  apply Finset.sum_le_sum
  intro j _
  by_cases ha : 0 ≤ (A e j : ℝ)
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx j).1 ha)
  · exact (min_le_right _ _).trans
      (mul_le_mul_of_nonpos_left (hx j).2 (le_of_not_ge ha))

omit [Fintype E] in
/-- Every real feasible point has canonical slack within a finite integer box. -/
theorem canonical_slack_bounds (A : Matrix E J ℤ) (b : E → ℤ)
    (l u : J → ℤ) (x : J → ℝ) (hx : Feasible A b l u x) (e : E) :
    0 ≤ (b e : ℝ) - (realMatrix A *ᵥ x) e ∧
    (b e : ℝ) - (realMatrix A *ᵥ x) e ≤ (b e - rowMinimum A l u e : ℤ) := by
  constructor
  · exact sub_nonneg.mpr (hx.2 e)
  · rw [Int.cast_sub]
    exact sub_le_sub_left (rowMinimum_le A l u x hx.1 e) _

omit [Fintype E] in
lemma real_mulVec (A : Matrix E J ℤ) (x : J → ℤ) :
    realVector (A *ᵥ x) = realMatrix A *ᵥ realVector x := by
  ext e
  exact (Int.castRingHom ℝ).map_mulVec A x e

omit [Fintype J] in
lemma real_mul {W : Type} (B : Matrix W E ℤ) (A : Matrix E J ℤ) :
    realMatrix (B * A) = realMatrix B * realMatrix A := by
  ext v j
  simp [realMatrix, Matrix.mul_apply]

/-- A primitive integer generator recovers an integer scalar from the real
kernel identity. Thus the integer kernel condition used below introduces
no stronger assumption than the paper's real kernel statement. -/
theorem integer_kernel_of_real_kernel {W : Type}
    (B : Matrix W E ℤ) (z : E → ℤ) (chosen : E) (hz : z chosen = 1)
    (hk : ∀ w : E → ℝ, realMatrix B *ᵥ w = 0 →
      ∃ c : ℝ, ∀ e, w e = c * (z e : ℝ)) :
    ∀ w : E → ℤ, B *ᵥ w = 0 → ∃ c : ℤ, ∀ e, w e = c * z e := by
  intro w hw
  have hreal : realMatrix B *ᵥ realVector w = 0 := by
    rw [← real_mulVec, hw]
    funext v
    exact Int.cast_zero
  obtain ⟨c, hc⟩ := hk (realVector w) hreal
  have he : c = (w chosen : ℝ) := by simpa [realVector, hz] using (hc chosen).symm
  refine ⟨w chosen, ?_⟩
  intro e
  have h := hc e
  rw [he] at h
  dsimp [realVector] at h
  exact_mod_cast h

/-- The integer-box conclusion of the paper's unicyclic argument.

The hypothesis on the joined matrix is discharged for concrete incidence
matrices by `Flow.incidence_totallyUnimodular`. The kernel hypothesis is
discharged for the actual functional base by `Kernel.base_kernel_iff`.
No integral-flow optimum, feasible integer point, or circle is assumed.
-/
theorem integer_box_of_network_kernel {W : Type} [Fintype W]
    [DecidableEq E] [DecidableEq J]
    (B : Matrix W E ℤ) (D : Matrix W J ℤ) (A : Matrix E J ℤ)
    (b : E → ℤ) (l u : J → ℤ) (z : E → ℤ) (chosen : E)
    (hTU : (Matrix.fromCols D B).IsTotallyUnimodular)
    (hBA : B * A = D)
    (hz : ∀ e, z e = 0 ∨ z e = 1) (hzchosen : z chosen = 1)
    (hkernel : ∀ w : E → ℤ, B *ᵥ w = 0 →
      ∃ c : ℤ, ∀ e, w e = c * z e)
    (x₀ : J → ℝ) (hx₀ : Feasible A b l u x₀) :
    ∃ x : J → ℤ, (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      (∀ e, (A *ᵥ x) e ≤ b e) ∧
      (∀ e, 0 ≤ b e - (A *ᵥ x) e ∧
        b e - (A *ᵥ x) e ≤ b e - rowMinimum A l u e) := by
  classical
  let U : E → ℤ := fun e => b e - rowMinimum A l u e
  let s₀ : E → ℝ := fun e => (b e : ℝ) - (realMatrix A *ᵥ x₀) e
  let H := Matrix.fromCols D B
  let lo : J ⊕ E → ℤ := Sum.elim l (fun _ => 0)
  let hi : J ⊕ E → ℤ := Sum.elim u U
  let v₀ : J ⊕ E → ℝ := Sum.elim x₀ s₀
  let cost : J ⊕ E → ℝ := Sum.elim (fun j => (A chosen j : ℝ))
    (fun e => if e = chosen then 1 else 0)
  have hBAreal : realMatrix B * realMatrix A = realMatrix D := by
    rw [← real_mul, hBA]
  have hs₀ : realMatrix A *ᵥ x₀ + s₀ = realVector b := by
    ext e
    simp [s₀, realVector]
  have hbal₀ : realMatrix D *ᵥ x₀ + realMatrix B *ᵥ s₀ =
      realVector (B *ᵥ b) := by
    rw [← hBAreal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, hs₀, real_mulVec]
  have hv₀ : v₀ ∈ Flow.boundedFlowSet H (B *ᵥ b) lo hi := by
    constructor
    · intro v
      have hh := congrFun hbal₀ v
      simpa [H, v₀, Matrix.mulVec, dotProduct, realMatrix, realVector,
        Fintype.sum_sum_type, Matrix.fromCols] using hh
    · intro e
      rcases e with j | e
      · exact hx₀.1 j
      · simpa [lo, hi, v₀, s₀, U] using canonical_slack_bounds A b l u x₀ hx₀ e
  obtain ⟨v, hbal, hbox, hopt⟩ := Flow.bounded_flow_integer_minimizer_cost
    H (B *ᵥ b) lo hi hTU ⟨v₀, hv₀⟩ cost
  let x : J → ℤ := fun j => v (.inl j)
  let s : E → ℤ := fun e => v (.inr e)
  have hbal' : D *ᵥ x + B *ᵥ s = B *ᵥ b := by
    ext w
    have hh := congrFun hbal w
    simpa [H, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromCols, x, s] using hh
  have hnull : B *ᵥ (A *ᵥ x + s - b) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBA, hbal', sub_self]
  obtain ⟨c, hc⟩ := hkernel (A *ᵥ x + s - b) hnull
  have hcostR : ((A *ᵥ x) chosen : ℝ) + (s chosen : ℝ) ≤ (b chosen : ℝ) := by
    have hh := hopt v₀ hv₀
    simpa [cost, v₀, x, s, s₀, Fintype.sum_sum_type,
      Matrix.mulVec, dotProduct, realMatrix, Int.cast_sum, Int.cast_mul] using hh
  have hcost : (A *ᵥ x) chosen + s chosen ≤ b chosen := by exact_mod_cast hcostR
  have hs : ∀ e, 0 ≤ s e := fun e => (hbox (.inr e)).1
  have hrec := SiHCapacity.integer_reconstruction (A *ᵥ x) s b z c chosen
    hs hz hzchosen hc hcost
  have hxb : ∀ j, l j ≤ x j ∧ x j ≤ u j := fun j => hbox (.inl j)
  refine ⟨x, hxb, hrec.2.1, ?_⟩
  intro e
  constructor
  · exact sub_nonneg.mpr (hrec.2.1 e)
  · have hr : rowMinimum A l u e ≤ (A *ᵥ x) e := by
      have := rowMinimum_le A l u (realVector x)
        (fun j => by dsimp [realVector]; exact_mod_cast hxb j) e
      rw [← real_mulVec] at this
      dsimp [realVector] at this
      exact_mod_cast this
    exact sub_le_sub_left hr _

#print axioms rowMinimum_le
#print axioms canonical_slack_bounds
#print axioms integer_kernel_of_real_kernel
#print axioms integer_box_of_network_kernel

end OneRing.Box
