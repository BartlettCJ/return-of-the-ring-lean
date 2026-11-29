import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-!
# The endpoint-cycle splice in the v1.32 certificate construction

An absent successor is an endpoint.  Swapping the outgoing arrows at a cycle
vertex and an endpoint is the exact splice used by the paper.  These proofs
construct that swap, prove its invariants, and prove that it concatenates a
disjoint path and cycle into a longer simple path.  Existence of a global
path/cycle decomposition is not assumed to be a theorem of this file.
-/

namespace OneRing.Circle

variable {S V : Type*} [DecidableEq S]

/-- At most one physical position points to any given physical position. -/
def PartialInjective (next : S → Option S) : Prop :=
  ∀ x y z, next x = some z → next y = some z → x = y

/-- Every present physical edge obeys the visible dynamics. -/
def Respects (f : V → V) (label : S → V) (next : S → Option S) : Prop :=
  ∀ x y, next x = some y → label y = f (label x)

/-- Exchange two outgoing arrows; an endpoint is represented by `none`. -/
def splice (next : S → Option S) (u v : S) : S → Option S :=
  fun x => next (Equiv.swap u v x)

theorem splice_at_left (next : S → Option S) (u v : S) :
    splice next u v u = next v := by simp [splice]

theorem splice_at_right (next : S → Option S) (u v : S) :
    splice next u v v = next u := by simp [splice]

theorem splice_elsewhere (next : S → Option S) (u v x : S)
    (hu : x ≠ u) (hv : x ≠ v) : splice next u v x = next x := by
  simp [splice, Equiv.swap_apply_of_ne_of_ne hu hv]

/-- The splice preserves the no-merging condition on physical successors. -/
theorem splice_partialInjective (next : S → Option S) (u v : S)
    (hinj : PartialInjective next) : PartialInjective (splice next u v) := by
  intro x y z hx hy
  exact (Equiv.swap u v).injective (hinj _ _ z hx hy)

/-- The same-label requirement is exactly what preserves correct visible edges. -/
theorem splice_respects (f : V → V) (label : S → V) (next : S → Option S)
    (u v : S) (same_label : label u = label v) (hnext : Respects f label next) :
    Respects f label (splice next u v) := by
  intro x y hxy
  have h := hnext (Equiv.swap u v x) y hxy
  simpa only [Equiv.apply_swap_eq_self same_label] using h

/-- The old and new endpoints of each label are explicitly in bijection. -/
def spliceEndpointEquiv (label : S → V) (next : S → Option S) (u v : S)
    (same_label : label u = label v) (y : V) :
    {x // next x = none ∧ label x = y} ≃
      {x // splice next u v x = none ∧ label x = y} where
  toFun x := ⟨Equiv.swap u v x.val, by
    constructor
    · simpa [splice] using x.property.1
    · simpa only [Equiv.apply_swap_eq_self same_label] using x.property.2⟩
  invFun x := ⟨Equiv.swap u v x.val, by
    constructor
    · exact x.property.1
    · simpa only [Equiv.apply_swap_eq_self same_label] using x.property.2⟩
  left_inv := by intro x; apply Subtype.ext; simp
  right_inv := by intro x; apply Subtype.ext; simp

/-- In particular, all endpoint quotas by label survive every splice. -/
theorem splice_endpoint_counts [Fintype S] [DecidableEq V]
    (label : S → V) (next : S → Option S) (u v : S)
    (same_label : label u = label v) (y : V) :
    Fintype.card {x // next x = none ∧ label x = y} =
      Fintype.card {x // splice next u v x = none ∧ label x = y} :=
  Fintype.card_congr (spliceEndpointEquiv label next u v same_label y)

/-- A path with last index `r`, followed by a cycle listing beginning just
after its cut vertex.  Only indices through `r+k` are used. -/
def splicePath (p c : ℕ → S) (r : ℕ) (i : ℕ) : S :=
  if i ≤ r then p i else c (i - (r + 1))

/-- A path and a disjoint cycle merge into a simple path after the actual
outgoing-arrow splice.  The cases `r=0` and `k=1` cover isolated endpoints
and self-loops.  Bounded index injectivity spells out physical distinctness. -/
theorem splice_path_cycle
    (next : S → Option S) (p c : ℕ → S) (r k : ℕ)
    (hk : 0 < k)
    (path_edges : ∀ i, i < r → next (p i) = some (p (i + 1)))
    (path_end : next (p r) = none)
    (path_inj : ∀ i, i ≤ r → ∀ j, j ≤ r → p i = p j → i = j)
    (cycle_edges : ∀ j, j < k - 1 → next (c j) = some (c (j + 1)))
    (cycle_close : next (c (k - 1)) = some (c 0))
    (cycle_inj : ∀ i, i < k → ∀ j, j < k → c i = c j → i = j)
    (disjoint : ∀ i, i ≤ r → ∀ j, j < k → p i ≠ c j) :
    (∀ i, i < r + k →
      splice next (c (k - 1)) (p r) (splicePath p c r i) =
        some (splicePath p c r (i + 1))) ∧
    splice next (c (k - 1)) (p r) (splicePath p c r (r + k)) = none ∧
    (∀ i, i ≤ r + k → ∀ j, j ≤ r + k →
      splicePath p c r i = splicePath p c r j → i = j) := by
  have hlast : k - 1 < k := by omega
  constructor
  · intro i hi
    by_cases hir : i < r
    · have hi0 : i ≤ r := by omega
      have hi1 : i + 1 ≤ r := by omega
      have hne_u : p i ≠ c (k - 1) := disjoint i hi0 (k - 1) hlast
      have hne_v : p i ≠ p r := by
        intro h
        have := path_inj i hi0 r (by omega) h
        omega
      simpa only [splicePath, if_pos hi0, if_pos hi1,
        splice_elsewhere next _ _ _ hne_u hne_v] using path_edges i hir
    · by_cases hie : i = r
      · subst i
        have hnot : ¬ r + 1 ≤ r := by omega
        simpa [splicePath, hnot, splice_at_right] using cycle_close
      · have hi0 : ¬ i ≤ r := by omega
        have hi1 : ¬ i + 1 ≤ r := by omega
        have hj : i - (r + 1) < k - 1 := by omega
        have hjk : i - (r + 1) < k := by omega
        have hstep : i + 1 - (r + 1) = i - (r + 1) + 1 := by omega
        have hne_u : c (i - (r + 1)) ≠ c (k - 1) := by
          intro h
          have := cycle_inj (i - (r + 1)) hjk (k - 1) hlast h
          omega
        have hne_v : c (i - (r + 1)) ≠ p r :=
          (disjoint r (by omega) (i - (r + 1)) hjk).symm
        simpa only [splicePath, if_neg hi0, if_neg hi1, hstep,
          splice_elsewhere next _ _ _ hne_u hne_v] using
          cycle_edges (i - (r + 1)) hj
  · constructor
    · have hn : ¬ r + k ≤ r := by omega
      have he : r + k - (r + 1) = k - 1 := by omega
      simpa only [splicePath, if_neg hn, he, splice_at_left] using path_end
    · intro i hi j hj hij
      by_cases hir : i ≤ r <;> by_cases hjr : j ≤ r
      · exact path_inj i hir j hjr (by simpa [splicePath, hir, hjr] using hij)
      · have hjk : j - (r + 1) < k := by omega
        exact False.elim (disjoint i hir (j - (r + 1)) hjk
          (by simpa [splicePath, hir, hjr] using hij))
      · have hik : i - (r + 1) < k := by omega
        exact False.elim (disjoint j hjr (i - (r + 1)) hik
          (by simpa [splicePath, hir, hjr] using hij.symm))
      · have hik : i - (r + 1) < k := by omega
        have hjk : j - (r + 1) < k := by omega
        have he := cycle_inj (i - (r + 1)) hik (j - (r + 1)) hjk
          (by simpa [splicePath, hir, hjr] using hij)
        omega

end OneRing.Circle

#print axioms OneRing.Circle.splice_partialInjective
#print axioms OneRing.Circle.splice_respects
#print axioms OneRing.Circle.splice_endpoint_counts
#print axioms OneRing.Circle.splice_path_cycle
