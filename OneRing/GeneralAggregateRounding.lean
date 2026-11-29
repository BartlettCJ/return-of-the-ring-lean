import OneRing.NetworkThreshold

/-!
# Integer reconstruction from a strict unit relaxation

The original incidence and primitive nonnegative kernel suffice to round
a uniform cycle excess strictly below one down to zero. All integrality
is supplied by the existing bounded-flow integer optimum theorem.
-/
namespace OneRing.GeneralAggregate
open Matrix
open scoped BigOperators

variable {W E J : Type} [Fintype W] [Fintype E] [Fintype J]
  [DecidableEq E] [DecidableEq J]

theorem integer_of_strict_unit_relaxation
    (B : Matrix W E ℤ) (D : Matrix W J ℤ) (A : Matrix E J ℤ)
    (b z : E → ℤ) (chosen : E)
    (hTU : (Matrix.fromCols D B).IsTotallyUnimodular)
    (hBA : B * A = D) (hBz : B *ᵥ z = 0)
    (hz : ∀ e, z e = 0 ∨ z e = 1) (hzchosen : z chosen = 1)
    (hkernel : ∀ w : E → ℤ, B *ᵥ w = 0 → ∃ c : ℤ, ∀ e, w e = c * z e)
    (x₀ : J → ℝ) (hx₀ : ∀ j, 0 ≤ x₀ j)
    (δ : ℝ) (hδ : δ < 1)
    (hrows : ∀ e, (Box.realMatrix A *ᵥ x₀) e ≤ (b e : ℝ) + δ * (z e : ℝ)) :
    ∃ x : J → ℤ, (∀ j, 0 ≤ x j) ∧ ∀ e, (A *ᵥ x) e ≤ b e := by
  classical
  let s₀ : E → ℝ := fun e => (b e : ℝ) + δ * (z e : ℝ) - (Box.realMatrix A *ᵥ x₀) e
  let v₀ : J ⊕ E → ℝ := Sum.elim x₀ s₀
  let lo : J ⊕ E → ℤ := fun _ => 0
  let hi : J ⊕ E → ℤ := fun e => ⌈v₀ e⌉
  let H := Matrix.fromCols D B
  have hs : Box.realMatrix A *ᵥ x₀ + s₀ = Box.realVector b + δ • Box.realVector z := by
    ext e
    simp [s₀, Box.realVector]
  have hBzR : Box.realMatrix B *ᵥ Box.realVector z = 0 := by
    rw [← Box.real_mulVec, hBz]
    ext w
    simp [Box.realVector]
  have hbal : Box.realMatrix D *ᵥ x₀ + Box.realMatrix B *ᵥ s₀ =
      Box.realVector (B *ᵥ b) := by
    have hBAreal : Box.realMatrix B * Box.realMatrix A = Box.realMatrix D := by
      rw [← Box.real_mul, hBA]
    rw [← hBAreal, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, hs, Matrix.mulVec_add, Matrix.mulVec_smul, hBzR,
      smul_zero, add_zero, ← Box.real_mulVec]
  have hv₀ : v₀ ∈ Flow.boundedFlowSet H (B *ᵥ b) lo hi := by
    constructor
    · intro w
      simpa [H, v₀, Matrix.mulVec, dotProduct, Box.realMatrix, Box.realVector,
        Fintype.sum_sum_type, Matrix.fromCols] using congrFun hbal w
    · intro e
      constructor
      · cases e with
        | inl j => simpa [lo, v₀] using hx₀ j
        | inr e => simpa [lo, v₀, s₀] using sub_nonneg.mpr (hrows e)
      · exact Int.le_ceil (v₀ e)
  let cost := NetworkThreshold.coefficients A chosen
  obtain ⟨v, hvbal, hvbox, hvmin⟩ := Flow.bounded_flow_integer_minimizer_cost
    H (B *ᵥ b) lo hi hTU ⟨v₀, hv₀⟩ cost
  have hscore : (NetworkThreshold.integerScore A chosen v : ℝ) ≤ (b chosen : ℝ) + δ := by
    have hm := hvmin v₀ hv₀
    rw [← NetworkThreshold.score_eq_sum, ← NetworkThreshold.score_eq_sum] at hm
    change NetworkThreshold.score A chosen (Box.realVector v) ≤
      NetworkThreshold.score A chosen v₀ at hm
    rw [← NetworkThreshold.integerScore_cast] at hm
    simpa [NetworkThreshold.score, v₀, s₀, hzchosen] using hm
  have hcost : NetworkThreshold.integerScore A chosen v ≤ b chosen := by
    have hlt : (NetworkThreshold.integerScore A chosen v : ℝ) < ((b chosen + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hltZ : NetworkThreshold.integerScore A chosen v < b chosen + 1 := by exact_mod_cast hlt
    omega
  obtain ⟨x, hxb, hxr⟩ := NetworkThreshold.reconstruct_below_threshold
    B D A b (fun _ => 0) (fun j => hi (.inl j)) (fun e => hi (.inr e)) z chosen
    hBA hz hzchosen hkernel v hvbal (by
      intro e
      cases e <;> simpa [NetworkThreshold.lower, NetworkThreshold.upper, lo] using hvbox _) hcost
  exact ⟨x, fun j => (hxb j).1, hxr⟩

#print axioms integer_of_strict_unit_relaxation
end OneRing.GeneralAggregate
