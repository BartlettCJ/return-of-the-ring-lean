import OneRing.Core
import OneRing.GraphKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing endpoint-free target cycles, with exact natural-number counts

The quota is stated as the paper's finite sum on each actual target cycle.
The construction deletes only continuing-prefix counts and keeps all endpoint
and suffix counts unchanged. Its anchor conclusion supplies the cycle/path
splicing construction.
-/

open scoped BigOperators
open Function

namespace OneRing.EndpointDeletion

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices of the target cycle in the weak component of y. For periodic y,
    `cycleVertices_iff_reaches` identifies this set with the actual cycle orbit. -/
noncomputable def cycleVertices (f : V → V) (y : V) : Finset V :=
  Finset.univ.filter (fun v => v ∈ periodicPts f ∧ Kernel.SameComponent f y v)

/-- The exact quota: eta is 1 precisely when cycle demand has positive total. -/
def CycleQuota (f : V → V) (a h : V → ℕ) : Prop :=
  ∀ y, y ∈ periodicPts f →
    (if 0 < ∑ v ∈ cycleVertices f y, a v then 1 else 0) ≤
      ∑ v ∈ cycleVertices f y, h v

/-- Equivalent phase-disjunction form of the integral quota. -/
def EndpointQuota (f : V → V) (a h : V → ℕ) : Prop :=
  ∀ y, y ∈ periodicPts f → 0 < a y →
    ∃ v, 0 < h v ∧ v ∈ periodicPts f ∧ Kernel.SameComponent f y v

omit [Fintype V] [DecidableEq V] in
lemma sameComponent_refl (f : V → V) (v : V) : Kernel.SameComponent f v v :=
  Relation.EqvGen.refl v

omit [Fintype V] [DecidableEq V] in
lemma sameComponent_edge (f : V → V) (v : V) : Kernel.SameComponent f v (f v) :=
  Relation.EqvGen.rel v (f v) rfl

omit [Fintype V] [DecidableEq V] in
lemma sameComponent_trans (f : V → V) {u v w : V}
    (huv : Kernel.SameComponent f u v) (hvw : Kernel.SameComponent f v w) :
    Kernel.SameComponent f u w := Relation.EqvGen.trans u v w huv hvw

omit [Fintype V] [DecidableEq V] in
lemma sameComponent_iterate (f : V → V) (v : V) (n : ℕ) :
    Kernel.SameComponent f v (f^[n] v) := by
  induction n with
  | zero => exact sameComponent_refl f v
  | succ n ih =>
    rw [iterate_succ_apply']
    exact sameComponent_trans f ih (sameComponent_edge f _)

omit [DecidableEq V] in
/-- This is the actual cycle, not merely a collection sharing a graph label. -/
theorem cycleVertices_iff_reaches (f : V → V) {y : V}
    (hy : y ∈ periodicPts f) (v : V) :
    v ∈ cycleVertices f y ↔ Kernel.Reaches f y v := by
  classical
  simp only [cycleVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hc⟩
    exact Kernel.periodic_sameComponent_reaches f hy hv hc
  · rintro ⟨n, rfl⟩
    refine ⟨?_, sameComponent_iterate f y n⟩
    rcases hy with ⟨k, hk, hy⟩
    exact ⟨k, hk, hy.apply_iterate n⟩

omit [Fintype V] [DecidableEq V] in
lemma nat_sum_positive_iff (s : Finset V) (x : V → ℕ) :
    0 < ∑ v ∈ s, x v ↔ ∃ v ∈ s, 0 < x v := by
  constructor
  · intro hs
    by_contra h
    push_neg at h
    have hz : ∑ v ∈ s, x v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      exact Nat.eq_zero_of_le_zero (h v hv)
    omega
  · rintro ⟨v, hv, hp⟩
    have hle := Finset.single_le_sum (fun u _ => Nat.zero_le (x u)) hv
    omega

omit [DecidableEq V] in
/-- The paper's aggregate integer quota is exactly the endpoint phase
    disjunction. No analogous assertion is made for fractional vectors. -/
theorem cycleQuota_iff_endpointQuota (f : V → V) (a h : V → ℕ) :
    CycleQuota f a h ↔ EndpointQuota f a h := by
  classical
  constructor
  · intro hq y hy hay
    have hmem : y ∈ cycleVertices f y := by
      simp [cycleVertices, hy, sameComponent_refl]
    have hpos : 0 < ∑ v ∈ cycleVertices f y, a v :=
      (nat_sum_positive_iff _ _).mpr ⟨y, hmem, hay⟩
    have hs := hq y hy
    rw [if_pos hpos] at hs
    obtain ⟨v, hv, hp⟩ := (nat_sum_positive_iff (cycleVertices f y) h).mp
      (show 0 < ∑ v ∈ cycleVertices f y, h v by omega)
    have hm := (Finset.mem_filter.mp hv).2
    exact ⟨v, hp, hm.1, hm.2⟩
  · intro hq y hy
    by_cases hp : 0 < ∑ v ∈ cycleVertices f y, a v
    · rw [if_pos hp]
      obtain ⟨v, hv, hav⟩ := (nat_sum_positive_iff _ _).mp hp
      have hvm := (Finset.mem_filter.mp hv).2
      obtain ⟨w, hw, hwp, hvw⟩ := hq v hvm.1 hav
      have hwm : w ∈ cycleVertices f y := by
        simp only [cycleVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hwp, sameComponent_trans f hvm.2 hvw⟩
      have hsum := (nat_sum_positive_iff (cycleVertices f y) h).mpr ⟨w, hwm, hw⟩
      omega
    · simp [hp]

lemma sum_push_indicator_nat (f : V → V) (g : V → ℕ) (p : V → Prop) :
    (∑ v, if p v then OneRing.push f g v else 0) =
      ∑ u, if p (f u) then g u else 0 := by
  classical
  calc
    _ = ∑ v, ∑ u, if p v ∧ f u = v then g u else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hp : p v <;> simp [hp, OneRing.push]
    _ = ∑ u, ∑ v, if p v ∧ f u = v then g u else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_eq_single (f u)]
      · simp
      · intro v hv hne
        simp [Ne.symm hne]
      · simp

/-- No positive continuing flow can enter an f-closed endpoint-free set
    from outside. This applies to any union of endpoint-free target cycles. -/
theorem no_incoming_to_endpoint_free (f : V → V) (g h : V → ℕ) (C : V → Prop)
    (hclosed : ∀ v, C v → C (f v)) (hfree : ∀ v, C v → h v = 0)
    (hmatch : ∀ v, OneRing.push f g v ≤ g v + h v)
    (u : V) (hu : ¬ C u) (hfu : C (f u)) : g u = 0 := by
  classical
  have hpoint : ∀ v ∈ (Finset.univ : Finset V),
      (if C v then g v else 0) ≤ (if C (f v) then g v else 0) := by
    intro v hv
    by_cases hcv : C v
    · simp [hcv, hclosed v hcv]
    · simp [hcv]
  have hsum : (∑ v, if C (f v) then g v else 0) ≤
      ∑ v, if C v then g v else 0 := by
    rw [← sum_push_indicator_nat f g C]
    apply Finset.sum_le_sum
    intro v hv
    by_cases hcv : C v
    · simpa [hcv, hfree v hcv] using hmatch v
    · simp [hcv]
  have heq := (Finset.sum_eq_sum_iff_of_le hpoint).mp
    (le_antisymm (Finset.sum_le_sum hpoint) hsum)
  have hu0 := heq u (Finset.mem_univ u)
  simpa [hu, hfu] using hu0.symm

/-- Delete continuing counts on C, without changing any endpoint count. -/
noncomputable def eraseOn (C : V → Prop) (g : V → ℕ) (v : V) : ℕ :=
  if C v then 0 else g v

omit [Fintype V] [DecidableEq V] in
lemma eraseOn_le (C : V → Prop) (g : V → ℕ) (v : V) : eraseOn C g v ≤ g v := by
  by_cases hv : C v <;> simp [eraseOn, hv]

lemma push_monotone (f : V → V) (g g' : V → ℕ) (hle : ∀ v, g' v ≤ g v) (y : V) :
    OneRing.push f g' y ≤ OneRing.push f g y := by
  apply Finset.sum_le_sum
  intro v hv
  by_cases hfv : f v = y <;> simp [hfv, hle]

/-- Deleting an endpoint-free closed set with zero demand preserves every
    one of the original certificate inequalities. -/
theorem eraseOn_preserves_certificate (f : V → V) (T : ℕ) (a m g h : V → ℕ)
    (hc : CoreCertificate f T a m g h) (C : V → Prop)
    (hclosed : ∀ v, C v → C (f v)) (hfree : ∀ v, C v → h v = 0)
    (hdemand : ∀ v, C v → a v = 0) :
    CoreCertificate f T a m (eraseOn C g) h := by
  rcases hc with ⟨_, hh, hd, hm, hcap⟩
  refine ⟨fun _ => Nat.zero_le _, hh, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : C v
    · simp [eraseOn, hv, hdemand v hv]
    · simpa [eraseOn, hv] using hd v
  · intro v
    by_cases hv : C v
    · have hz : OneRing.push f (eraseOn C g) v = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        by_cases hfu : f u = v
        · by_cases hcu : C u
          · simp [hfu, eraseOn, hcu]
          · have huc := no_incoming_to_endpoint_free f g h C hclosed hfree hm u hcu
              (hfu.symm ▸ hv)
            simp [hfu, eraseOn, hcu, huc]
        · simp [hfu]
      simp [hz]
    · have hle := push_monotone f g (eraseOn C g) (eraseOn_le C g) v
      have hv' : eraseOn C g v = g v := by simp [eraseOn, hv]
      rw [hv']
      exact hle.trans (hm v)
  · intro v
    exact (Nat.add_le_add_right (eraseOn_le C g v) _).trans (hcap v)

/-- Exactly the cycle vertices in components with no cycle endpoint. -/
def BadCycle (f : V → V) (h : V → ℕ) (v : V) : Prop :=
  v ∈ periodicPts f ∧
    ∀ w, w ∈ periodicPts f → Kernel.SameComponent f v w → h w = 0

omit [Fintype V] [DecidableEq V] in
lemma badCycle_closed (f : V → V) (h : V → ℕ) (v : V) (hv : BadCycle f h v) :
    BadCycle f h (f v) := by
  rcases hv with ⟨hp, hz⟩
  refine ⟨?_, ?_⟩
  · rcases hp with ⟨n, hn, hp⟩
    exact ⟨n, hn, hp.apply⟩
  · intro w hwp hcw
    exact hz w hwp (sameComponent_trans f (sameComponent_edge f v) hcw)

omit [Fintype V] [DecidableEq V] in
lemma badCycle_endpoint_zero (f : V → V) (h : V → ℕ) (v : V) (hv : BadCycle f h v) :
    h v = 0 := hv.2 v hv.1 (sameComponent_refl f v)

omit [Fintype V] [DecidableEq V] in
lemma badCycle_demand_zero (f : V → V) (a h : V → ℕ)
    (hq : EndpointQuota f a h) (v : V) (hv : BadCycle f h v) : a v = 0 := by
  by_contra hne
  obtain ⟨w, hw, hwp, hcw⟩ := hq v hv.1 (Nat.pos_of_ne_zero hne)
  have hz := hv.2 w hwp hcw
  omega

/-- Numerical pruning fully constructs the continuing vector needed for
    same-label splicing. The returned anchor is on the actual forward cycle. -/
theorem prune_endpoint_free_cycles (f : V → V) (T : ℕ) (a m g h : V → ℕ)
    (hc : CoreCertificate f T a m g h) (hq : CycleQuota f a h) :
    ∃ g' : V → ℕ,
      (∀ v, g' v ≤ g v) ∧ CoreCertificate f T a m g' h ∧
      ∀ y, 0 < g' y + h y → y ∈ periodicPts f →
        ∃ z j, 0 < h z ∧ z = f^[j] y := by
  classical
  let g' := eraseOn (BadCycle f h) g
  have hq' := (cycleQuota_iff_endpointQuota f a h).mp hq
  refine ⟨g', eraseOn_le _ _, ?_, ?_⟩
  · exact eraseOn_preserves_certificate f T a m g h hc (BadCycle f h)
      (badCycle_closed f h) (badCycle_endpoint_zero f h)
      (badCycle_demand_zero f a h hq')
  · intro y hy hpy
    by_cases hhy : 0 < h y
    · exact ⟨y, 0, hhy, rfl⟩
    have hnot : ¬ BadCycle f h y := by
      intro hbad
      have hg0 : g' y = 0 := by simp [g', eraseOn, hbad]
      omega
    have hend : ∃ z, 0 < h z ∧ z ∈ periodicPts f ∧ Kernel.SameComponent f y z := by
      by_contra hnone
      apply hnot
      refine ⟨hpy, ?_⟩
      intro z hzp hyz
      by_contra hne
      exact hnone ⟨z, Nat.pos_of_ne_zero hne, hzp, hyz⟩
    obtain ⟨z, hz, hzp, hyz⟩ := hend
    obtain ⟨j, hj⟩ := Kernel.periodic_sameComponent_reaches f hpy hzp hyz
    exact ⟨z, j, hz, hj.symm⟩

end OneRing.EndpointDeletion
