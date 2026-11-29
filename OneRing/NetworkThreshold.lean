import OneRing.UnicyclicBox

/-!
# Exact one-flow cost-threshold criterion

The chosen network and cost are explicit. Existence of an integer optimum is
proved by the bounded-flow theorem. The threshold equivalence does not assume
that the original inequality system has an integer solution. Arbitrary finite
slack bounds are permitted if they retain all canonical feasible slacks; the
paper's common bound is a separate, proved application of this hypothesis.
-/

namespace OneRing.NetworkThreshold

open Matrix Set
open scoped BigOperators

variable {W E J : Type} [Fintype W] [Fintype E] [Fintype J]
  [DecidableEq E] [DecidableEq J]

def lower (l : J → ℤ) : J ⊕ E → ℤ := Sum.elim l (fun _ => 0)
def upper (u : J → ℤ) (U : E → ℤ) : J ⊕ E → ℤ := Sum.elim u U

def networkSet (B : Matrix W E ℤ) (D : Matrix W J ℤ) (b : E → ℤ)
    (l u : J → ℤ) (U : E → ℤ) : Set ((J ⊕ E) → ℝ) :=
  Flow.boundedFlowSet (Matrix.fromCols D B) (B *ᵥ b) (lower l) (upper u U)

def coefficients (A : Matrix E J ℤ) (chosen : E) : J ⊕ E → ℝ :=
  Sum.elim (fun j => (A chosen j : ℝ)) (fun e => if e = chosen then 1 else 0)

def score (A : Matrix E J ℤ) (chosen : E) (v : J ⊕ E → ℝ) : ℝ :=
  (Box.realMatrix A *ᵥ (fun j => v (.inl j))) chosen + v (.inr chosen)

def integerScore (A : Matrix E J ℤ) (chosen : E) (v : J ⊕ E → ℤ) : ℤ :=
  (A *ᵥ (fun j => v (.inl j))) chosen + v (.inr chosen)

omit [Fintype W] [DecidableEq J] in
lemma score_eq_sum (A : Matrix E J ℤ) (chosen : E) (v : J ⊕ E → ℝ) :
    score A chosen v = ∑ e, coefficients A chosen e * v e := by
  simp [score, coefficients, Matrix.mulVec, dotProduct, Box.realMatrix,
    Fintype.sum_sum_type]

omit [Fintype W] [Fintype E] [DecidableEq E] [DecidableEq J] in
lemma integerScore_cast (A : Matrix E J ℤ) (chosen : E) (v : J ⊕ E → ℤ) :
    (integerScore A chosen v : ℝ) = score A chosen (Box.realVector v) := by
  simp [integerScore, score, Box.realVector, Box.realMatrix, Matrix.mulVec, dotProduct]

omit [Fintype W] [DecidableEq E] [DecidableEq J] in
/-- A real original solution is embedded as its actual canonical slack flow. -/
theorem embed_original (B : Matrix W E ℤ) (D : Matrix W J ℤ) (A : Matrix E J ℤ)
    (b : E → ℤ) (l u : J → ℤ) (U : E → ℤ) (chosen : E)
    (hBA : B * A = D) (x : J → ℝ) (hx : Box.Feasible A b l u x)
    (hU : ∀ e, (b e : ℝ) - (Box.realMatrix A *ᵥ x) e ≤ (U e : ℝ)) :
    ∃ v ∈ networkSet B D b l u U, score A chosen v = (b chosen : ℝ) := by
  let s : E → ℝ := fun e => (b e : ℝ) - (Box.realMatrix A *ᵥ x) e
  let v : J ⊕ E → ℝ := Sum.elim x s
  have hBAreal : Box.realMatrix B * Box.realMatrix A = Box.realMatrix D := by
    rw [← Box.real_mul, hBA]
  have hs : Box.realMatrix A *ᵥ x + s = Box.realVector b := by
    ext e
    simp [s, Box.realVector]
  have hb : Box.realMatrix D *ᵥ x + Box.realMatrix B *ᵥ s =
      Box.realVector (B *ᵥ b) := by
    rw [← hBAreal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, hs, Box.real_mulVec]
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro w
    simpa [v, Matrix.mulVec, dotProduct, Box.realMatrix, Box.realVector,
      Fintype.sum_sum_type, Matrix.fromCols] using congrFun hb w
  · intro e
    rcases e with j | e
    · exact hx.1 j
    · change ((0 : ℤ) : ℝ) ≤ s e ∧ s e ≤ (U e : ℝ)
      exact ⟨by simpa [s] using sub_nonneg.mpr (hx.2 e), hU e⟩
  · simp [score, v, s]

omit [Fintype W] [DecidableEq E] [DecidableEq J] in
/-- An integer network flow below the threshold reconstructs a genuine
integer solution in the original coordinate box. -/
theorem reconstruct_below_threshold
    (B : Matrix W E ℤ) (D : Matrix W J ℤ) (A : Matrix E J ℤ)
    (b : E → ℤ) (l u : J → ℤ) (U z : E → ℤ) (chosen : E)
    (hBA : B * A = D)
    (hz : ∀ e, z e = 0 ∨ z e = 1) (hzchosen : z chosen = 1)
    (hkernel : ∀ w : E → ℤ, B *ᵥ w = 0 → ∃ c : ℤ, ∀ e, w e = c * z e)
    (v : J ⊕ E → ℤ)
    (hbal : Matrix.fromCols D B *ᵥ v = B *ᵥ b)
    (hbounds : ∀ e, lower l e ≤ v e ∧ v e ≤ upper u U e)
    (hcost : integerScore A chosen v ≤ b chosen) :
    ∃ x : J → ℤ, (∀ j, l j ≤ x j ∧ x j ≤ u j) ∧
      ∀ e, (A *ᵥ x) e ≤ b e := by
  let x : J → ℤ := fun j => v (.inl j)
  let s : E → ℤ := fun e => v (.inr e)
  have hb : D *ᵥ x + B *ᵥ s = B *ᵥ b := by
    ext w
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols, x, s]
      using congrFun hbal w
  have hnull : B *ᵥ (A *ᵥ x + s - b) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBA, hb, sub_self]
  obtain ⟨c, hc⟩ := hkernel (A *ᵥ x + s - b) hnull
  have hs : ∀ e, 0 ≤ s e := fun e => (hbounds (.inr e)).1
  have hr := SiHCapacity.integer_reconstruction (A *ᵥ x) s b z c chosen hs hz hzchosen hc hcost
  exact ⟨x, fun j => hbounds (.inl j), hr.2.1⟩

/-- Every nonempty network has an integer optimum for the exact threshold cost. -/
theorem network_integer_optimum (B : Matrix W E ℤ) (D : Matrix W J ℤ)
    (A : Matrix E J ℤ) (b : E → ℤ) (l u : J → ℤ) (U : E → ℤ) (chosen : E)
    (hTU : (Matrix.fromCols D B).IsTotallyUnimodular)
    (hne : (networkSet B D b l u U).Nonempty) :
    ∃ v : J ⊕ E → ℤ,
      Matrix.fromCols D B *ᵥ v = B *ᵥ b ∧
      (∀ e, lower l e ≤ v e ∧ v e ≤ upper u U e) ∧
      ∀ w ∈ networkSet B D b l u U,
        score A chosen (Box.realVector v) ≤ score A chosen w := by
  obtain ⟨v, hb, hbox, hmin⟩ := Flow.bounded_flow_integer_minimizer_cost
    (Matrix.fromCols D B) (B *ᵥ b) (lower l) (upper u U) hTU hne (coefficients A chosen)
  refine ⟨v, hb, hbox, ?_⟩
  intro w hw
  simpa only [score_eq_sum, Box.realVector] using hmin w hw

/-- Exact correctness of one bounded minimum-cost-flow test. A negative
network result or an optimum above the threshold rules out original feasibility.
The existential optimizer on the right is produced by `network_integer_optimum`.
-/
theorem feasibility_iff_acceptable_optimum
    (B : Matrix W E ℤ) (D : Matrix W J ℤ) (A : Matrix E J ℤ)
    (b : E → ℤ) (l u : J → ℤ) (U z : E → ℤ) (chosen : E)
    (hTU : (Matrix.fromCols D B).IsTotallyUnimodular) (hBA : B * A = D)
    (hz : ∀ e, z e = 0 ∨ z e = 1) (hzchosen : z chosen = 1)
    (hkernel : ∀ w : E → ℤ, B *ᵥ w = 0 → ∃ c : ℤ, ∀ e, w e = c * z e)
    (hU : ∀ x : J → ℝ, Box.Feasible A b l u x →
      ∀ e, (b e : ℝ) - (Box.realMatrix A *ᵥ x) e ≤ (U e : ℝ)) :
    (∃ x : J → ℝ, Box.Feasible A b l u x) ↔
    ∃ v : J ⊕ E → ℤ,
      Matrix.fromCols D B *ᵥ v = B *ᵥ b ∧
      (∀ e, lower l e ≤ v e ∧ v e ≤ upper u U e) ∧
      (∀ w ∈ networkSet B D b l u U,
        score A chosen (Box.realVector v) ≤ score A chosen w) ∧
      integerScore A chosen v ≤ b chosen := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v₀, hv₀, hcost₀⟩ := embed_original B D A b l u U chosen hBA x hx (hU x hx)
    obtain ⟨v, hb, hbox, hopt⟩ := network_integer_optimum B D A b l u U chosen hTU ⟨v₀, hv₀⟩
    refine ⟨v, hb, hbox, hopt, ?_⟩
    have h := hopt v₀ hv₀
    rw [hcost₀, ← integerScore_cast] at h
    exact_mod_cast h
  · rintro ⟨v, hb, hbox, _, hcost⟩
    obtain ⟨x, hxbox, hxrows⟩ := reconstruct_below_threshold B D A b l u U z chosen
      hBA hz hzchosen hkernel v hb hbox hcost
    refine ⟨Box.realVector x, ?_, ?_⟩
    · intro j
      dsimp [Box.realVector]
      exact_mod_cast hxbox j
    · intro e
      rw [← Box.real_mulVec]
      dsimp [Box.realVector]
      exact_mod_cast hxrows e

#print axioms embed_original
#print axioms reconstruct_below_threshold
#print axioms network_integer_optimum
#print axioms feasibility_iff_acceptable_optimum

end OneRing.NetworkThreshold
