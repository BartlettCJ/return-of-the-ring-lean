import OneRing.GeneralAggregateRounding
import OneRing.GeneralAggregateRouting
import OneRing.ForcedEndpoint
import OneRing.CertificateCasts

/-!
# A common gate for endpoint arcs landing on the cycle

Each selected endpoint column is rerouted to a new gate vertex. A unit
cycle path corrects its capacity column. The added quota row is a twig,
so the primitive base kernel remains unchanged.
-/
namespace OneRing.GeneralAggregate.Gate
open Matrix Representation Function
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

abbrev GVertex (V : Type) := Vertex V ⊕ Unit
abbrev GArc (V : Type) := BaseArc V ⊕ Unit

def baseTail : GArc V → GVertex V :=
  Sum.elim (Sum.inl ∘ Kernel.tail) (fun _ => .inr ())
def baseHead (f : V → V) (y : V) : GArc V → GVertex V :=
  Sum.elim (Sum.inl ∘ Kernel.head f) (fun _ => .inl (.J y))
def B (f : V → V) (y : V) : Matrix (GVertex V) (GArc V) ℤ :=
  Flow.incidence baseTail (baseHead f y)

def selected (S : Finset V) : ExtraArc V → Prop
  | .g _ => False
  | .h v => v ∈ S
instance (S : Finset V) (e : ExtraArc V) : Decidable (selected S e) := by
  cases e <;> unfold selected <;> infer_instance

noncomputable def correction (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f) : ExtraArc V → BaseArc V → ℤ
  | .g _ => 0
  | .h v => if v ∈ S then route f connected y hy (f^[T+1] v) else 0

noncomputable def A (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f) : Matrix (GArc V) (ExtraArc V) ℤ
  | .inl b, e => Representation.A f T b e + correction f connected T S y hy e b
  | .inr _, e => if selected S e then -1 else 0

def extraTail : ExtraArc V → GVertex V := Sum.inl ∘ Representation.extraTail
def extraHead (f : V → V) (T : ℕ) (S : Finset V) (e : ExtraArc V) : GVertex V :=
  if selected S e then .inr () else .inl (Representation.extraHead f T e)
def D (f : V → V) (T : ℕ) (S : Finset V) : Matrix (GVertex V) (ExtraArc V) ℤ :=
  Flow.incidence extraTail (extraHead f T S)

def budget (a m : V → ℤ) : GArc V → ℤ :=
  Sum.elim (Representation.budget a m) (fun _ => -1)
noncomputable def cycleVector (f : V → V) : GArc V → ℤ :=
  Sum.elim (Kernel.cycleVector f) (fun _ => 0)

@[simp] lemma B_old_old (f : V → V) (y : V) (w : Vertex V) (e : BaseArc V) :
    B f y (.inl w) (.inl e) = Kernel.incidence f w e := by
  simp [B, Flow.incidence, baseHead, baseTail, Kernel.incidence]
@[simp] lemma B_old_new (f : V → V) (y : V) (w : Vertex V) :
    B f y (.inl w) (.inr ()) = if Vertex.J y = w then 1 else 0 := by
  simp [B, Flow.incidence, baseHead, baseTail]
@[simp] lemma B_new_old (f : V → V) (y : V) (e : BaseArc V) :
    B f y (.inr ()) (.inl e) = 0 := by
  simp [B, Flow.incidence, baseHead, baseTail]
@[simp] lemma B_new_new (f : V → V) (y : V) :
    B f y (.inr ()) (.inr ()) = -1 := by
  simp [B, Flow.incidence, baseHead, baseTail]

theorem incidence_mul_A (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f)
    (hheads : ∀ v ∈ S, f^[T+1] v ∈ periodicPts f) :
    B f y * A f connected T S y hy = D f T S := by
  ext w e
  cases w with
  | inl w =>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, B_old_old, B_old_new,
      A, Fintype.sum_unique, mul_add, Finset.sum_add_distrib]
    have hcol := Representation.column_boundary (R := ℤ) f T e w
    change (∑ b, Kernel.incidence f w b * Representation.A f T b e) =
      Representation.D f T w e at hcol
    rw [hcol]
    cases e with
    | g v => simp [correction, selected, D, Flow.incidence, extraTail, extraHead,
        Representation.D]
    | h v =>
      by_cases hv : v ∈ S
      · have hr := route_boundary f connected y hy (f^[T+1] v) (hheads v hv) w
        change (∑ b, Kernel.incidence f w b * route f connected y hy (f^[T+1] v) b) = _ at hr
        simp only [correction, hv, if_true]
        rw [hr]
        simp only [Representation.D, Representation.extraHead, Representation.extraTail,
          selected, hv, if_true, D, Flow.incidence, extraHead, extraTail,
          Function.comp_apply, Sum.inr_ne_inl, Sum.inl.injEq, if_false]
        simp only [show (default : Unit) = () from rfl, B_old_new]
        ring
      · simp [correction, selected, hv, D, Flow.incidence, extraTail, extraHead,
          Representation.D]
  | inr u =>
    cases u
    simp [Matrix.mul_apply, Fintype.sum_sum_type, A, D, Flow.incidence,
      extraHead, extraTail]

theorem joined_totallyUnimodular (f : V → V) (T : ℕ) (S : Finset V) (y : V) :
    (Matrix.fromCols (D f T S) (B f y)).IsTotallyUnimodular := by
  let tails : ExtraArc V ⊕ GArc V → GVertex V := Sum.elim extraTail baseTail
  let heads : ExtraArc V ⊕ GArc V → GVertex V := Sum.elim (extraHead f T S) (baseHead f y)
  have heq : Matrix.fromCols (D f T S) (B f y) = Flow.incidence tails heads := by
    ext w e
    cases e <;> rfl
  rw [heq]
  exact Flow.incidence_totallyUnimodular tails heads

theorem gate_kernel [Nonempty V] (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (y : V)
    (w : GArc V → ℤ) (hw : B f y *ᵥ w = 0) :
    ∃ c : ℤ, ∀ e, w e = c * cycleVector f e := by
  have hnew : w (.inr ()) = 0 := by
    have h := congrFun hw (.inr ())
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
  have hold : ∀ v, Kernel.boundary f (fun e => w (.inl e)) v = 0 := by
    intro v
    have h := congrFun hw (.inl v)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hnew, Kernel.boundary] using h
  obtain ⟨c, hc⟩ := (Kernel.base_kernel_iff f connected (fun e => w (.inl e))).mp hold
  refine ⟨c, ?_⟩
  intro e
  cases e with
  | inl e => exact hc e
  | inr u => cases u; simp [cycleVector, hnew]

theorem cycle_boundary_zero (f : V → V) (y : V) : B f y *ᵥ cycleVector f = 0 := by
  have hold : ∀ w, Kernel.boundary f (Kernel.cycleVector (R := ℤ) f) w = 0 := by
    apply (Kernel.boundary_zero_iff f _).mpr
    refine ⟨by simp [Kernel.cycleVector], by simp [Kernel.cycleVector], ?_⟩
    intro v
    exact Kernel.push_periodic_indicator f 1 v
  ext w
  cases w with
  | inl w => simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      cycleVector, Kernel.boundary] using hold w
  | inr u => cases u; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cycleVector]

lemma correction_nonneg (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f) (e : ExtraArc V) (b : BaseArc V) :
    0 ≤ correction f connected T S y hy e b := by
  cases e with
  | g v => exact le_rfl
  | h v =>
    by_cases hv : v ∈ S
    · simpa [correction, hv] using (route_bounds f connected y hy (f^[T+1] v) b).1
    · simp [correction, hv]

lemma correction_le (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f) (v : V) (b : BaseArc V) :
    correction f connected T S y hy (.h v) b ≤
      if v ∈ S ∧ f^[T+1] v ≠ y then Kernel.cycleVector f b else 0 := by
  by_cases hv : v ∈ S
  · by_cases heq : f^[T+1] v = y
    · simp [correction, hv, heq, route_self]
    · rw [correction, if_pos hv, if_pos ⟨hv, heq⟩]
      exact (route_bounds f connected y hy (f^[T+1] v) b).2
  · simp [correction, hv]

lemma gate_row (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f) (g h : V → ℤ) :
    (A f connected T S y hy *ᵥ pack g h) (.inr ()) = -(∑ v ∈ S, h v) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_extraArc]
  simp [A, selected, pack, Finset.sum_neg_distrib]

#print axioms incidence_mul_A
#print axioms gate_kernel
end OneRing.GeneralAggregate.Gate
