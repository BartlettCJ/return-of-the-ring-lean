import OneRing.PureCycleAggregate
import OneRing.Components

/-!
# Exact component decomposition of the aggregate real relaxation

Unlike a replacement of the real aggregate quota by an endpoint phase,
this file preserves the sums over cycle vertices exactly. It supplies the
common representation bridge for restricted aggregate-integrality results.
-/
namespace OneRing.Components
open Function Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Local and global cycle membership agree inside the actual component fibre. -/
theorem local_cycleVertices_iff (f : V → V) (c : Component f)
    (y v : LocalVertex f c) :
    v ∈ EndpointDeletion.cycleVertices (localNext f c) y ↔
      v.val ∈ EndpointDeletion.cycleVertices f y.val := by
  classical
  have hglob : Kernel.SameComponent f y.val v.val :=
    (componentOf_eq_iff f y.val v.val).mp (y.property.trans v.property.symm)
  simp only [EndpointDeletion.cycleVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [local_periodic_iff]
  simp [localNext_connected, hglob]

omit [DecidableEq V] in
/-- Every global cycle vertex lies in its target's actual component fibre. -/
theorem cycleVertices_component (f : V → V) (c : Component f)
    (y : LocalVertex f c) (v : V) (hv : v ∈ EndpointDeletion.cycleVertices f y.val) :
    componentOf f v = c := by
  classical
  have hsame := (Finset.mem_filter.mp hv).2.2
  exact ((componentOf_eq_iff f y.val v).mpr hsame).symm.trans y.property

omit [DecidableEq V] in
/-- Exact sum correspondence over actual local/global target-cycle vertices,
valid for natural, integer, real, or any additive commutative-monoid values. -/
theorem cycleVertices_sum_restrict {R : Type*} [AddCommMonoid R]
    (f : V → V) (c : Component f) (y : LocalVertex f c) (x : V → R) :
    (∑ v ∈ EndpointDeletion.cycleVertices (localNext f c) y, restrict f c x v) =
      ∑ v ∈ EndpointDeletion.cycleVertices f y.val, x v := by
  classical
  apply Finset.sum_bij (fun v _ => v.val)
  · intro v hv
    exact (local_cycleVertices_iff f c y v).mp hv
  · intro v hv w hw heq
    exact Subtype.ext heq
  · intro v hv
    let vl : LocalVertex f c := ⟨v, cycleVertices_component f c y v hv⟩
    exact ⟨vl, (local_cycleVertices_iff f c y vl).mpr hv, rfl⟩
  · intro v hv
    rfl

omit [DecidableEq V] in
/-- The aggregate real quota is preserved exactly, without replacing it by
a coordinatewise disjunction or assuming an integer witness. -/
theorem realCycleQuota_iff_components (f : V → V) (a : V → ℕ) (h : V → ℝ) :
    RealCycleQuota f a h ↔ ∀ c : Component f,
      RealCycleQuota (localNext f c) (restrict f c a) (restrict f c h) := by
  constructor
  · intro hq c y hy
    have hs := hq y.val ((local_periodic_iff f c y).mp hy)
    simpa only [cycleVertices_sum_restrict] using hs
  · intro hq y hy
    let c := componentOf f y
    let yl : LocalVertex f c := ⟨y, rfl⟩
    have hs := hq c yl ((local_periodic_iff f c yl).mpr hy)
    simpa only [cycleVertices_sum_restrict] using hs

/-- Every inequality family of the real relaxation decomposes faithfully. -/
theorem realNumericCertificate_iff_components (f : V → V) (T : ℕ) (a m : V → ℕ)
    (g h : V → ℝ) :
    RealNumericCertificate f T a m g h ↔ ∀ c : Component f,
      RealNumericCertificate (localNext f c) T (restrict f c a) (restrict f c m)
        (restrict f c g) (restrict f c h) := by
  rw [RealNumericCertificate, coreCertificate_iff_components, realCycleQuota_iff_components]
  constructor
  · rintro ⟨hc, hq⟩ c
    exact ⟨hc c, hq c⟩
  · intro hc
    exact ⟨fun c => (hc c).1, fun c => (hc c).2⟩

/-- Actual local aggregate witnesses can be assembled with no shared variables. -/
theorem exists_realNumericCertificate_iff_components (f : V → V) (T : ℕ) (a m : V → ℕ) :
    (∃ g h : V → ℝ, RealNumericCertificate f T a m g h) ↔
      ∀ c : Component f, ∃ g h : LocalVertex f c → ℝ,
        RealNumericCertificate (localNext f c) T (restrict f c a) (restrict f c m) g h := by
  constructor
  · rintro ⟨g, h, hc⟩ c
    exact ⟨restrict f c g, restrict f c h,
      (realNumericCertificate_iff_components f T a m g h).mp hc c⟩
  · intro hc
    choose g h hcert using hc
    refine ⟨assemble f g, assemble f h, ?_⟩
    apply (realNumericCertificate_iff_components f T a m _ _).mpr
    intro c
    simpa only [restrict_assemble] using hcert c

#print axioms cycleVertices_sum_restrict
#print axioms realCycleQuota_iff_components
#print axioms exists_realNumericCertificate_iff_components
end OneRing.Components
