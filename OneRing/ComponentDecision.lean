import OneRing.Components
import OneRing.CertificateCasts

/-!
# Global correctness of the component and endpoint-phase reduction

The theorem relates the exact integer certificate to local real feasibility
problems on actual connected components. A demanded component tests one
forced endpoint per actual cycle vertex; an undemanded one has one unforced
test. The total number of tests is proved at most the original label count.
This is reduction correctness and a count of flow calls, not a formalised
polynomial-time implementation of a minimum-cost-flow backend.
-/
namespace OneRing.Components
open Function Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- The full integer certificate decomposes over the actual quotient fibres. -/
theorem numericCertificate_iff_components (f : V → V) (T : ℕ) (a m g h : V → ℕ) :
    NumericCertificate f T a m g h ↔
      ∀ c : Component f, NumericCertificate (localNext f c) T
        (restrict f c a) (restrict f c m) (restrict f c g) (restrict f c h) := by
  rw [NumericCertificate, coreCertificate_iff_components, cycleQuota_iff_components]
  constructor
  · rintro ⟨hc, hq⟩ c
    exact ⟨hc c, hq c⟩
  · intro hc
    exact ⟨fun c => (hc c).1, fun c => (hc c).2⟩

/-- Independent local integer certificates assemble into a global one. -/
theorem exists_numericCertificate_iff_components (f : V → V) (T : ℕ) (a m : V → ℕ) :
    (∃ g h, NumericCertificate f T a m g h) ↔
      ∀ c : Component f, ∃ g h : LocalVertex f c → ℕ,
        NumericCertificate (localNext f c) T (restrict f c a) (restrict f c m) g h := by
  constructor
  · rintro ⟨g, h, hc⟩ c
    exact ⟨restrict f c g, restrict f c h, (numericCertificate_iff_components f T a m g h).mp hc c⟩
  · intro hc
    choose g h hcert using hc
    refine ⟨assemble f g, assemble f h, ?_⟩
    apply (numericCertificate_iff_components f T a m _ _).mpr
    intro c
    simpa only [restrict_assemble] using hcert c

/-- Exactly the paper's positive demand on the target cycle itself. -/
def HasCycleDemand (f : V → V) (a : V → ℕ) : Prop :=
  ∃ y, y ∈ periodicPts f ∧ 0 < a y

omit [DecidableEq V] in
/-- On a connected component, the quota is an existential forced-coordinate
condition whenever its target cycle carries a positive demand. -/
theorem cycleQuota_iff_phase (f : V → V)
    (connected : ∀ v w, Kernel.SameComponent f v w) (a h : V → ℕ) :
    EndpointDeletion.CycleQuota f a h ↔
      (HasCycleDemand f a → ∃ y, y ∈ periodicPts f ∧ 1 ≤ h y) := by
  rw [EndpointDeletion.cycleQuota_iff_endpointQuota]
  constructor
  · intro hq hd
    obtain ⟨v, hv, hav⟩ := hd
    obtain ⟨y, hhy, hyp, _⟩ := hq v hv hav
    exact ⟨y, hyp, hhy⟩
  · intro hq v hv hav
    obtain ⟨y, hyp, hhy⟩ := hq ⟨v, hv, hav⟩
    exact ⟨y, hhy, hyp, connected v y⟩

/-- The local real test specified in the paper: either one unforced system,
or a disjunction of forced systems at actual cycle vertices. -/
noncomputable def RealPhaseTest (f : V → V) (T : ℕ) (a m : V → ℕ) : Prop :=
  if HasCycleDemand f a then
    ∃ y, y ∈ periodicPts f ∧ ∃ g h : V → ℝ,
      CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h ∧ 1 ≤ h y
  else
    ∃ g h : V → ℝ, CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h

/-- Exact local correctness, using the proved real-to-natural forced endpoint theorem. -/
theorem numeric_iff_real_phase [Nonempty V] (f : V → V)
    (connected : ∀ v w, Kernel.SameComponent f v w) (T : ℕ) (a m : V → ℕ) :
    (∃ g h, NumericCertificate f T a m g h) ↔ RealPhaseTest f T a m := by
  by_cases hd : HasCycleDemand f a
  · simp only [RealPhaseTest, if_pos hd]
    constructor
    · rintro ⟨g, h, hc, hq⟩
      obtain ⟨y, hyp, hhy⟩ := (cycleQuota_iff_phase f connected a h).mp hq hd
      exact ⟨y, hyp, (OneRing.forced_real_iff_natural f connected T a m y).mpr ⟨g, h, hc, hhy⟩⟩
    · rintro ⟨y, hyp, hr⟩
      obtain ⟨g, h, hc, hhy⟩ := (OneRing.forced_real_iff_natural f connected T a m y).mp hr
      exact ⟨g, h, hc, (cycleQuota_iff_phase f connected a h).mpr (fun _ => ⟨y, hyp, hhy⟩)⟩
  · simp only [RealPhaseTest, if_neg hd]
    constructor
    · rintro ⟨g, h, hc, _⟩
      exact (OneRing.unforced_real_iff_natural f connected T a m).mpr ⟨g, h, hc⟩
    · intro hr
      obtain ⟨g, h, hc⟩ := (OneRing.unforced_real_iff_natural f connected T a m).mp hr
      exact ⟨g, h, hc, (cycleQuota_iff_phase f connected a h).mpr (fun hdem => (hd hdem).elim)⟩

/-- The global phase test uses only the actual quotient components. -/
def AllComponentRealTests (f : V → V) (T : ℕ) (a m : V → ℕ) : Prop :=
  ∀ c : Component f, RealPhaseTest (localNext f c) T (restrict f c a) (restrict f c m)

/-- Global certificate existence is exactly the local real phase tests.
In particular no aggregate fractional quota is substituted for the integer disjunction. -/
theorem global_numeric_iff_component_real_tests (f : V → V) (T : ℕ) (a m : V → ℕ) :
    (∃ g h, NumericCertificate f T a m g h) ↔ AllComponentRealTests f T a m := by
  rw [exists_numericCertificate_iff_components]
  apply forall_congr'
  intro c
  exact numeric_iff_real_phase (localNext f c) (localNext_connected f c) T
    (restrict f c a) (restrict f c m)

/-- Number of actual target-cycle vertices in a component. -/
noncomputable def localCycleSize (f : V → V) (c : Component f) : ℕ :=
  Fintype.card {v : LocalVertex f c // v ∈ periodicPts (localNext f c)}

/-- Worst-case number of local tests in the specified phase search. -/
noncomputable def localTestCount (f : V → V) (a : V → ℕ) (c : Component f) : ℕ :=
  if HasCycleDemand (localNext f c) (restrict f c a) then localCycleSize f c else 1

omit [DecidableEq V] in
lemma localCycleSize_positive (f : V → V) (c : Component f) : 0 < localCycleSize f c := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (LocalVertex f c))
  obtain ⟨y, _, hy⟩ := Kernel.exists_reachable_periodic (localNext f c) v
  exact Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩

omit [DecidableEq V] in
lemma localTestCount_le_cycleSize (f : V → V) (a : V → ℕ) (c : Component f) :
    localTestCount f a c ≤ localCycleSize f c := by
  unfold localTestCount
  split_ifs
  · exact le_rfl
  · exact localCycleSize_positive f c

/-- The cycle vertices across all quotient fibres correspond bijectively to
the periodic vertices of the original function, with no repetitions. -/
noncomputable def periodicPartitionEquiv (f : V → V) :
    (Σ c : Component f, {v : LocalVertex f c // v ∈ periodicPts (localNext f c)}) ≃
      {v : V // v ∈ periodicPts f} where
  toFun p := ⟨p.2.val.val, (local_periodic_iff f p.1 p.2.val).mp p.2.property⟩
  invFun v := ⟨componentOf f v.val,
    ⟨⟨v.val, rfl⟩, (local_periodic_iff f (componentOf f v.val) ⟨v.val, rfl⟩).mpr v.property⟩⟩
  left_inv := by
    rintro ⟨c, ⟨⟨v, hv⟩, hp⟩⟩
    cases hv
    rfl
  right_inv := by intro v; rfl

omit [DecidableEq V] in
/-- Exact conservation of the number of target-cycle vertices. -/
theorem sum_localCycleSize (f : V → V) :
    ∑ c : Component f, localCycleSize f c = Fintype.card {v : V // v ∈ periodicPts f} := by
  simp only [localCycleSize]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (periodicPartitionEquiv f)

omit [DecidableEq V] in
/-- The precise at-most-n flow-call bound from the main theorem. -/
theorem total_flow_tests_le_n (f : V → V) (a : V → ℕ) :
    ∑ c : Component f, localTestCount f a c ≤ Fintype.card V := by
  calc
    (∑ c : Component f, localTestCount f a c) ≤ ∑ c : Component f, localCycleSize f c :=
      Finset.sum_le_sum (fun c _ => localTestCount_le_cycleSize f a c)
    _ = Fintype.card {v : V // v ∈ periodicPts f} := sum_localCycleSize f
    _ ≤ Fintype.card V := Fintype.card_subtype_le _

#print axioms exists_numericCertificate_iff_components
#print axioms numeric_iff_real_phase
#print axioms global_numeric_iff_component_real_tests
#print axioms total_flow_tests_le_n

end OneRing.Components
