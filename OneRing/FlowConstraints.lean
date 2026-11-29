import OneRing.FlowTU
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Actual bounded-flow constraints

The inequality system here is exactly `H x = d` with integer coordinate
bounds, including negative lower bounds.  No integral witness is part of
the data.  This file proves TU of the augmented matrix and compactness.
-/
namespace OneRing.Flow
open Matrix Finset Set

/-- Arbitrary repetition and sign changes of rows preserve TU. -/
theorem signedRows_totallyUnimodular {I J K : Type*} (A : Matrix I J ℤ)
    (hA : A.IsTotallyUnimodular) (rows : K → I) (sign : K → SignType) :
    Matrix.IsTotallyUnimodular (fun k j => (sign k).cast * A (rows k) j : Matrix K J ℤ) := by
  intro n f g _ _
  have heq : Matrix.submatrix (fun k j => (sign k).cast * A (rows k) j : Matrix K J ℤ) f g =
      Matrix.diagonal (fun i => (sign (f i)).cast) * A.submatrix (rows ∘ f) g := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [heq, Matrix.det_mul, Matrix.det_diagonal]
  change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
  apply mul_mem
  · apply prod_mem
    intro i _
    exact Set.mem_range_self (sign (f i))
  · exact (Matrix.isTotallyUnimodular_iff A).mp hA n (rows ∘ f) g

/-- Rows of the inequality form are positive/negative balances and upper/lower bounds. -/
abbrev FlowRow (V E : Type*) := (V ⊕ E) × Bool

/-- Positive and negative copies of `[H; I]`. -/
def flowConstraintMatrix {V E : Type*} [DecidableEq E] (H : Matrix V E ℤ) :
    Matrix (FlowRow V E) E ℤ := fun r j =>
  (if r.2 then 1 else -1) * (Matrix.fromRows H (1 : Matrix E E ℤ)) r.1 j

/-- RHS exactly encoding `H x = d`, `l ≤ x ≤ u`. -/
def flowConstraintRhs {V E : Type*} (d : V → ℤ) (l u : E → ℤ) : FlowRow V E → ℤ
  | (Sum.inl v, true) => d v
  | (Sum.inl v, false) => -d v
  | (Sum.inr e, true) => u e
  | (Sum.inr e, false) => -l e

/-- The physical balances and integer coordinate box. -/
def boundedFlowSet {V E : Type*} [Fintype E] (H : Matrix V E ℤ)
    (d : V → ℤ) (l u : E → ℤ) : Set (E → ℝ) :=
  {x | (∀ v, ∑ e, (H v e : ℝ) * x e = (d v : ℝ)) ∧
    ∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ)}

theorem flowConstraintMatrix_totallyUnimodular {V E : Type*} [DecidableEq E]
    (H : Matrix V E ℤ) (hH : H.IsTotallyUnimodular) :
    (flowConstraintMatrix H).IsTotallyUnimodular := by
  have ht := signedRows_totallyUnimodular (Matrix.fromRows H (1 : Matrix E E ℤ))
    hH.fromRows_one (fun r : FlowRow V E => r.1)
    (fun r : FlowRow V E => if r.2 then 1 else -1)
  simpa only [flowConstraintMatrix, apply_ite, SignType.coe_one, SignType.coe_neg_one] using ht

lemma balance_pos_row {V E : Type*} [Fintype E] [DecidableEq E]
    (H : Matrix V E ℤ) (x : E → ℝ) (v : V) :
    (∑ e, (flowConstraintMatrix H (Sum.inl v, true) e : ℝ) * x e) =
      ∑ e, (H v e : ℝ) * x e := by
  simp [flowConstraintMatrix]

lemma balance_neg_row {V E : Type*} [Fintype E] [DecidableEq E]
    (H : Matrix V E ℤ) (x : E → ℝ) (v : V) :
    (∑ e, (flowConstraintMatrix H (Sum.inl v, false) e : ℝ) * x e) =
      -(∑ e, (H v e : ℝ) * x e) := by
  simp [flowConstraintMatrix, Finset.sum_neg_distrib]

lemma upper_bound_row {V E : Type*} [Fintype E] [DecidableEq E]
    (H : Matrix V E ℤ) (x : E → ℝ) (j : E) :
    (∑ e, (flowConstraintMatrix H (Sum.inr j, true) e : ℝ) * x e) = x j := by
  simp [flowConstraintMatrix, Matrix.one_apply]

lemma lower_bound_row {V E : Type*} [Fintype E] [DecidableEq E]
    (H : Matrix V E ℤ) (x : E → ℝ) (j : E) :
    (∑ e, (flowConstraintMatrix H (Sum.inr j, false) e : ℝ) * x e) = -x j := by
  simp [flowConstraintMatrix, Matrix.one_apply]

/-- The matrix representation preserves every equality and both coordinate bounds. -/
theorem boundedFlow_iff_inequalities {V E : Type*} [Fintype E] [DecidableEq E]
    (H : Matrix V E ℤ) (d : V → ℤ) (l u : E → ℤ) (x : E → ℝ) :
    x ∈ boundedFlowSet H d l u ↔
      ∀ r, ∑ e, (flowConstraintMatrix H r e : ℝ) * x e ≤ (flowConstraintRhs d l u r : ℝ) := by
  constructor
  · rintro ⟨hbal, hbox⟩ ⟨v | j, s⟩
    · cases s
      · simp [balance_neg_row, flowConstraintRhs, hbal v]
      · simp [balance_pos_row, flowConstraintRhs, hbal v]
    · cases s
      · simpa [lower_bound_row, flowConstraintRhs] using (hbox j).1
      · simpa [upper_bound_row, flowConstraintRhs] using (hbox j).2
  · intro h
    refine ⟨?_, ?_⟩
    · intro v
      have hp := h (Sum.inl v, true)
      have hn := h (Sum.inl v, false)
      simp only [balance_pos_row, flowConstraintRhs] at hp
      simp only [balance_neg_row, flowConstraintRhs, Int.cast_neg] at hn
      linarith
    · intro j
      have hp := h (Sum.inr j, true)
      have hn := h (Sum.inr j, false)
      simp only [upper_bound_row, flowConstraintRhs] at hp
      simp only [lower_bound_row, flowConstraintRhs, Int.cast_neg] at hn
      constructor <;> linarith

/-- Finite integer bounds make the real flow set compact. -/
theorem boundedFlowSet_isCompact {V E : Type*} [Fintype E]
    (H : Matrix V E ℤ) (d : V → ℤ) (l u : E → ℤ) :
    IsCompact (boundedFlowSet H d l u) := by
  have hc : IsClosed {x : E → ℝ | ∀ v, ∑ e, (H v e : ℝ) * x e = (d v : ℝ)} := by
    simp_rw [Set.setOf_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact {x : E → ℝ | ∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ)} := by
    simpa [Set.pi] using
      isCompact_univ_pi (fun e => isCompact_Icc (a := (l e : ℝ)) (b := (u e : ℝ)))
  exact hbox.inter_left hc

#print axioms flowConstraintMatrix_totallyUnimodular
#print axioms boundedFlow_iff_inequalities
#print axioms boundedFlowSet_isCompact

end OneRing.Flow
