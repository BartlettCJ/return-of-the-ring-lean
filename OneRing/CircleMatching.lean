import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Sum
import OneRing.CircleSplice

/-!
# The labelwise matching construction in the v1.32 circle certificate

Theorem `prefix_matching_exists` constructs the injective successor assignment
from the paper's numerical matching inequalities.  Its conclusion is actual
finite matching data, not a hypothesis that a matching exists.  Decomposition
of this matching into paths and cycles, and elimination of its cycles, are
separate obligations.
-/

namespace OneRing.Circle

open scoped BigOperators

variable {V : Type*}

/-- Distinct physical slots, with exactly `p v` slots carrying label `v`. -/
abbrev Slots (p : V → ℕ) := Σ v, Fin (p v)

/-- Cardinal inequalities on label fibres produce one global injective matching. -/
theorem labelled_matching_exists {C P : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Fintype P]
    (need : C → V) (label : P → V)
    (enough : ∀ v, Fintype.card {c // need c = v} ≤
      Fintype.card {p // label p = v}) :
    ∃ matchTo : C ↪ P, ∀ c, label (matchTo c) = need c := by
  classical
  let fibreMatch (v : V) : {c // need c = v} ↪ {p // label p = v} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (enough v))
  let allFibres : (Σ v, {c // need c = v}) ↪ Σ v, {p // label p = v} :=
    Function.Embedding.sigmaMap (Function.Embedding.refl V) fibreMatch
  let matchTo : C ↪ P := (Equiv.sigmaFiberEquiv need).symm.toEmbedding.trans
    (allFibres.trans (Equiv.sigmaFiberEquiv label).toEmbedding)
  refine ⟨matchTo, ?_⟩
  intro c
  exact (fibreMatch (need c) ⟨c, rfl⟩).property

/-- Reassociate the fibre of a slot label into a finite sigma type. -/
def slotFibreEquiv (p : V → ℕ) (r : V → V) (y : V) :
    {s : Slots p // r s.1 = y} ≃ Σ v, {_i : Fin (p v) // r v = y} where
  toFun s := ⟨s.val.1, ⟨s.val.2, s.property⟩⟩
  invFun s := ⟨⟨s.1, s.2.val⟩, s.2.property⟩
  left_inv := by intro s; rfl
  right_inv := by intro s; rfl

/-- The size of a successor-label fibre is the push-forward of slot counts. -/
theorem card_slot_fibre [Fintype V] [DecidableEq V] (p : V → ℕ)
    (r : V → V) (y : V) :
    Fintype.card {s : Slots p // r s.1 = y} =
      ∑ v, if r v = y then p v else 0 := by
  classical
  rw [Fintype.card_congr (slotFibreEquiv p r y), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : r v = y <;> simp [h]

/-- The numerical condition `P g ≤ g+h` constructs all prefix-successor
edges at once.  Different continuing slots have different targets; the target
has exactly the label prescribed by `f`.  Loops and zero slot counts are allowed. -/
theorem prefix_matching_exists [Fintype V] [DecidableEq V]
    (f : V → V) (g h : V → ℕ)
    (matching : ∀ y, (∑ v, if f v = y then g v else 0) ≤ g y + h y) :
    ∃ next : Slots g ↪ Slots (fun y => g y + h y),
      ∀ s, (next s).1 = f s.1 := by
  apply labelled_matching_exists (fun s : Slots g => f s.1)
    (fun s : Slots (fun y => g y + h y) => s.1)
  intro y
  have hcard : Fintype.card {s : Slots (fun v => g v + h v) // s.1 = y} =
      g y + h y := by
    simpa using card_slot_fibre (fun v => g v + h v) id y
  rw [card_slot_fibre g f y, hcard]
  exact matching y

/-- Continuing and endpoint slots are explicitly distinguished. -/
abbrev PrefixSlots (g h : V → ℕ) := Slots g ⊕ Slots h

def prefixLabel {g h : V → ℕ} : PrefixSlots g h → V :=
  Sum.elim Sigma.fst Sigma.fst

theorem card_slots_label [Fintype V] [DecidableEq V] (p : V → ℕ) (y : V) :
    Fintype.card {s : Slots p // s.1 = y} = p y := by
  simpa using card_slot_fibre p id y

/-- The tagged representation has exactly the paper's `g_y+h_y` prefix slots. -/
theorem card_prefix_label [Fintype V] [DecidableEq V]
    (g h : V → ℕ) (y : V) :
    Fintype.card {s : PrefixSlots g h // prefixLabel s = y} = g y + h y := by
  rw [Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum]
  change Fintype.card {s : Slots g // s.1 = y} +
    Fintype.card {s : Slots h // s.1 = y} = g y + h y
  rw [card_slots_label, card_slots_label]

/-- A complete physical prefix graph is constructed from the numerical
matching inequalities, with exactly `h_y` endpoints of every label. -/
theorem prefix_graph_exists [Fintype V] [DecidableEq V]
    (f : V → V) (g h : V → ℕ)
    (matching : ∀ y, (∑ v, if f v = y then g v else 0) ≤ g y + h y) :
    ∃ next : PrefixSlots g h → Option (PrefixSlots g h),
      PartialInjective next ∧ Respects f prefixLabel next ∧
      (∀ c : Slots g, next (Sum.inl c) ≠ none) ∧
      (∀ e : Slots h, next (Sum.inr e) = none) ∧
      (∀ y, Fintype.card {s // next s = none ∧ prefixLabel s = y} = h y) := by
  classical
  have enough (y : V) :
      Fintype.card {c : Slots g // f c.1 = y} ≤
        Fintype.card {p : PrefixSlots g h // prefixLabel p = y} := by
    rw [card_slot_fibre, card_prefix_label]
    exact matching y
  obtain ⟨target, target_label⟩ :=
    labelled_matching_exists (fun c : Slots g => f c.1) prefixLabel enough
  let next : PrefixSlots g h → Option (PrefixSlots g h) :=
    Sum.elim (fun c => some (target c)) (fun _ => none)
  refine ⟨next, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z hx hy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact congrArg Sum.inl (target.injective
          ((Option.some.inj hx).trans (Option.some.inj hy).symm))
      | inr y => simp [next] at hy
    | inr x => simp [next] at hx
  · intro x y hxy
    cases x with
    | inl x =>
      have h := Option.some.inj hxy
      simpa [h, prefixLabel] using target_label x
    | inr x => simp [next] at hxy
  · intro c
    simp [next]
  · intro e
    rfl
  · intro y
    rw [Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum]
    simpa [next, prefixLabel] using card_slots_label h y

end OneRing.Circle

#print axioms OneRing.Circle.labelled_matching_exists
#print axioms OneRing.Circle.prefix_matching_exists
#print axioms OneRing.Circle.prefix_graph_exists
