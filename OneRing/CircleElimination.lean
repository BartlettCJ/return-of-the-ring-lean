import OneRing.CircleSplice
import OneRing.GraphKernel
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Global elimination of internal cycles

The finite maximisation argument in this file replaces informal repeated
splicing by an actual existence proof.  A splice makes a formerly cyclic slot
terminate, preserves every old terminating slot, and preserves all matching
and endpoint-count invariants.  Hence a maximiser has no internal cycle.
-/

namespace OneRing.Circle

variable {S V : Type*}

/-- A position reaches an endpoint after finitely many present arrows. -/
inductive Terminates (next : S → Option S) : S → Prop
  | stop {x} : next x = none → Terminates next x
  | step {x y} : next x = some y → Terminates next y → Terminates next x

/-- Totalise a partial successor by leaving an endpoint fixed. -/
def nextTotal (next : S → Option S) (x : S) : S := (next x).getD x

theorem nonterminating_successor (next : S → Option S) (x : S)
    (hx : ¬ Terminates next x) :
    ∃ y, next x = some y ∧ ¬ Terminates next y := by
  cases he : next x with
  | none => exact False.elim (hx (.stop he))
  | some y => exact ⟨y, rfl, fun hy => hx (.step he hy)⟩

theorem nonterminating_total (next : S → Option S) (x : S)
    (hx : ¬ Terminates next x) : ¬ Terminates next (nextTotal next x) := by
  obtain ⟨y, hy, hny⟩ := nonterminating_successor next x hx
  simpa [nextTotal, hy] using hny

theorem nonterminating_iterate (next : S → Option S) (x : S)
    (hx : ¬ Terminates next x) (n : ℕ) :
    ¬ Terminates next ((nextTotal next)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact nonterminating_total next _ ih

/-- On a nonterminating trajectory totalisation never uses a fake self-loop. -/
theorem nonterminating_iterate_labels (f : V → V) (label : S → V)
    (next : S → Option S) (respects : Respects f label next) (x : S)
    (hx : ¬ Terminates next x) (n : ℕ) :
    label ((nextTotal next)^[n] x) = f^[n] (label x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := nonterminating_iterate next x hx n
    obtain ⟨y, hy, _⟩ := nonterminating_successor next _ hn
    rw [Function.iterate_succ_apply', nextTotal, hy]
    simp only [Option.getD_some]
    rw [respects _ y hy, ih, Function.iterate_succ_apply']

variable [DecidableEq S]

theorem splice_cut_terminates (next : S → Option S) (u v : S)
    (endpoint : next v = none) : Terminates (splice next u v) u :=
  .stop ((splice_at_left next u v).trans endpoint)

/-- Any nonterminating old trajectory that reaches the cut vertex now
terminates.  This is induction on a finite trajectory, not a cycle axiom. -/
theorem reaches_cut_terminates (next : S → Option S) (u v : S)
    (endpoint : next v = none) (n : ℕ) (x : S)
    (hx : ¬ Terminates next x) (reaches : (nextTotal next)^[n] x = u) :
    Terminates (splice next u v) x := by
  induction n generalizing x with
  | zero =>
    have hxu : x = u := reaches
    simpa [hxu] using splice_cut_terminates next u v endpoint
  | succ n ih =>
    by_cases hxu : x = u
    · simpa [hxu] using splice_cut_terminates next u v endpoint
    obtain ⟨y, hxy, hny⟩ := nonterminating_successor next x hx
    have hxv : x ≠ v := by
      intro h
      subst x
      exact hx (.stop endpoint)
    have hreaches : (nextTotal next)^[n] y = u := by
      simpa [Function.iterate_succ_apply, nextTotal, hxy] using reaches
    exact .step ((splice_elsewhere next u v x hxu hxv).trans hxy)
      (ih y hny hreaches)

/-- The former endpoint now traverses the broken cycle and still terminates. -/
theorem splice_old_endpoint_terminates (next : S → Option S) (u v : S)
    (endpoint : next v = none) (hu : ¬ Terminates next u)
    (k : ℕ) (hk : 0 < k) (period : (nextTotal next)^[k] u = u) :
    Terminates (splice next u v) v := by
  obtain ⟨y, hxy, hny⟩ := nonterminating_successor next u hu
  have reaches : (nextTotal next)^[k - 1] y = u := by
    have he : k = (k - 1) + 1 := by omega
    rw [he, Function.iterate_succ_apply] at period
    simpa [nextTotal, hxy] using period
  exact .step ((splice_at_right next u v).trans hxy)
    (reaches_cut_terminates next u v endpoint (k - 1) y hny reaches)

/-- No already terminating path is lost when a cycle is spliced into one. -/
theorem splice_preserves_termination (next : S → Option S) (u v : S)
    (endpoint : next v = none) (hu : ¬ Terminates next u)
    (new_v : Terminates (splice next u v) v) :
    ∀ x, Terminates next x → Terminates (splice next u v) x := by
  intro x hx
  induction hx with
  | @stop x he =>
    by_cases hxv : x = v
    · simpa [hxv] using new_v
    have hxu : x ≠ u := by intro h; subst x; exact hu (.stop he)
    exact .stop ((splice_elsewhere next u v x hxu hxv).trans he)
  | @step x y he hy ih =>
    have hxu : x ≠ u := by intro h; subst x; exact hu (.step he hy)
    have hxv : x ≠ v := by
      intro h
      subst x
      rw [endpoint] at he
      contradiction
    exact .step ((splice_elsewhere next u v x hxu hxv).trans he) ih

section Finite

variable [Fintype S] [DecidableEq V]

/-- Invariants retained throughout cycle elimination. -/
def Admissible (f : V → V) (label : S → V) (h : V → ℕ)
    (next : S → Option S) : Prop :=
  PartialInjective next ∧ Respects f label next ∧
    ∀ y, Fintype.card {s // next s = none ∧ label s = y} = h y

/-- Every periodic visible label present among the physical slots has an
endpoint somewhere on its forward target cycle.  This is a numerical anchor
condition after the paper's deletion of endpoint-free cycle circulations. -/
def CycleAnchors (f : V → V) (label : S → V) (h : V → ℕ) : Prop :=
  ∀ s, label s ∈ Function.periodicPts f →
    ∃ y j, 0 < h y ∧ y = f^[j] (label s)

/-- An admissible physical matching with the stated target-cycle endpoint
anchors can be replaced by one in which every position reaches an endpoint.
The endpoint counts and every correct visible edge are retained. -/
theorem eliminate_internal_cycles (f : V → V) (label : S → V) (h : V → ℕ)
    (initial : S → Option S) (hinitial : Admissible f label h initial)
    (anchors : CycleAnchors f label h) :
    ∃ next : S → Option S, Admissible f label h next ∧
      ∀ s, Terminates next s := by
  classical
  let candidates : Finset (S → Option S) :=
    Finset.univ.filter (Admissible f label h)
  let score (next : S → Option S) : ℕ :=
    (Finset.univ.filter (Terminates next)).card
  have hnonempty : candidates.Nonempty := ⟨initial, by simp [candidates, hinitial]⟩
  obtain ⟨best, hbest, hmax⟩ := Finset.exists_max_image candidates score hnonempty
  have hvalid : Admissible f label h best := (Finset.mem_filter.mp hbest).2
  refine ⟨best, hvalid, ?_⟩
  intro x
  by_contra hx
  obtain ⟨u, ⟨reachTime, hreaches⟩, hperiodic⟩ :=
    OneRing.Kernel.exists_reachable_periodic (nextTotal best) x
  have hnu : ¬ Terminates best u := by
    rw [← hreaches]
    exact nonterminating_iterate best x hx reachTime
  obtain ⟨k, hk, hperiod⟩ := hperiodic
  have hlabel_periodic : label u ∈ Function.periodicPts f := by
    refine ⟨k, hk, ?_⟩
    change f^[k] (label u) = label u
    rw [← nonterminating_iterate_labels f label best hvalid.2.1 u hnu k]
    exact congrArg label hperiod
  obtain ⟨y, j, hy, hyj⟩ := anchors u hlabel_periodic
  have hcard : 0 < Fintype.card {s // best s = none ∧ label s = y} := by
    rw [hvalid.2.2 y]
    exact hy
  obtain ⟨v, hv, hvlabel⟩ := Fintype.card_pos_iff.mp hcard
  let cut := (nextTotal best)^[j] u
  have hncut : ¬ Terminates best cut := nonterminating_iterate best u hnu j
  have hcutperiod : (nextTotal best)^[k] cut = cut :=
    hperiod.apply_iterate j
  have hlabel : label cut = label v := by
    change label ((nextTotal best)^[j] u) = label v
    rw [nonterminating_iterate_labels f label best hvalid.2.1 u hnu j,
      ← hyj, hvlabel]
  let improved := splice best cut v
  have himproved : Admissible f label h improved := by
    refine ⟨splice_partialInjective best cut v hvalid.1,
      splice_respects f label best cut v hlabel hvalid.2.1, ?_⟩
    intro z
    rw [← splice_endpoint_counts label best cut v hlabel z]
    exact hvalid.2.2 z
  have hnewv : Terminates improved v :=
    splice_old_endpoint_terminates best cut v hv hncut k hk hcutperiod
  have preserved := splice_preserves_termination best cut v hv hncut hnewv
  have hsubset : Finset.univ.filter (Terminates best) ⊆
      Finset.univ.filter (Terminates improved) := by
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, preserved s (Finset.mem_filter.mp hs).2⟩
  have hstrict : Finset.univ.filter (Terminates best) ⊂
      Finset.univ.filter (Terminates improved) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
    intro heq
    have hcut : cut ∈ Finset.univ.filter (Terminates improved) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact splice_cut_terminates best cut v hv
    rw [← heq] at hcut
    exact hncut (Finset.mem_filter.mp hcut).2
  have hbetter : score best < score improved := Finset.card_lt_card hstrict
  have hnotbetter : score improved ≤ score best := hmax improved
    (by simp [candidates, himproved])
  omega

end Finite
end OneRing.Circle

#print axioms OneRing.Circle.splice_preserves_termination
#print axioms OneRing.Circle.eliminate_internal_cycles
