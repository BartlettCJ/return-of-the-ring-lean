import OneRing.EndpointDeletion
import OneRing.CircleMatching
import OneRing.CircleElimination

/-!
# From the numerical certificate to an actual finite collection of paths

No matching, cycle-elimination, kernel, or endpoint-anchor hypothesis is
assumed here. All physical graph data are constructed from the four actual
integer certificate families.
-/

namespace OneRing.Circle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete physical prefix-graph construction, after deletion and
splicing. Every physical slot has a terminating successor chain, all present
edges follow f, and the endpoint counts are exactly the supplied h.
The only premises are the paper's integer certificate inequalities. -/
theorem pruned_terminating_graph (f : V → V) (T : ℕ) (a m g h : V → ℕ)
    (hc : CoreCertificate f T a m g h)
    (hq : EndpointDeletion.CycleQuota f a h) :
    ∃ g' : V → ℕ,
      (∀ v, g' v ≤ g v) ∧ CoreCertificate f T a m g' h ∧
      ∃ next : PrefixSlots g' h → Option (PrefixSlots g' h),
        Admissible f prefixLabel h next ∧ ∀ s, Terminates next s := by
  classical
  obtain ⟨g', hle, hcore, hanchors⟩ :=
    EndpointDeletion.prune_endpoint_free_cycles f T a m g h hc hq
  obtain ⟨initial, hinj, hrespect, _, _, hcounts⟩ :=
    prefix_graph_exists f g' h (fun y => hcore.2.2.2.1 y)
  have hanchor : CycleAnchors f (prefixLabel (g := g') (h := h)) h := by
    intro s hs
    rcases s with s | s
    · change s.1 ∈ Function.periodicPts f at hs
      have hpos : 0 < g' s.1 + h s.1 := by
        have := s.2.isLt
        omega
      exact hanchors s.1 hpos hs
    · change s.1 ∈ Function.periodicPts f at hs
      have hpos : 0 < g' s.1 + h s.1 := by
        have := s.2.isLt
        omega
      exact hanchors s.1 hpos hs
  obtain ⟨next, hadmissible, hterm⟩ :=
    eliminate_internal_cycles f prefixLabel h initial ⟨hinj, hrespect, hcounts⟩ hanchor
  exact ⟨g', hle, hcore, next, hadmissible, hterm⟩

end OneRing.Circle

#print axioms OneRing.Circle.pruned_terminating_graph
