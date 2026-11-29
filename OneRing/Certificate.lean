import OneRing.Core
import OneRing.EndpointDeletion
import OneRing.CircleAssembly

/-!
# Exact target predicates for v1.32 Theorem 2.1

Natural numbers represent the paper's nonnegative integers. Physical positions
are Fin w.length; the list is read periodically, including repeated wrapping.
Every label's exact inventory and its distinct good-start quota are explicit.
-/

namespace OneRing

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All four integer certificate families from Theorem 2.1. -/
def NumericCertificate (f : V → V) (T : ℕ) (a m g h : V → ℕ) : Prop :=
  CoreCertificate f T a m g h ∧ EndpointDeletion.CycleQuota f a h

/-- The actual number of distinct physical good starts carrying a fixed label. -/
noncomputable def goodCount (f : V → V) (T : ℕ) (w : List V)
    (hw : 0 < w.length) (y : V) : ℕ := by
  classical
  exact Fintype.card {i : Fin w.length //
    Circle.circularRead w hw i.val = y ∧ Circle.Good f T w hw i.val}

/-- A literal nonempty single circular word with exact inventories and demands. -/
def HasHost (f : V → V) (T : ℕ) (a m : V → ℕ) : Prop :=
  ∃ w : List V, ∃ hw : 0 < w.length,
    (∀ y, w.count y = m y) ∧ ∀ y, a y ≤ goodCount f T w hw y

/-- Alternative (i): one actual directed target cycle with equal positive
inventory on that cycle and zero inventory elsewhere. -/
def ExactCycleInventory (f : V → V) (m : V → ℕ) : Prop := by
  classical
  exact ∃ root, root ∈ Function.periodicPts f ∧
    ∃ c : ℕ, 0 < c ∧ ∀ v, m v =
      if v ∈ EndpointDeletion.cycleVertices f root then c else 0

end OneRing
