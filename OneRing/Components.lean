import OneRing.Core
import OneRing.EndpointDeletion
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic

/-!
# Actual functional components and block-diagonal certificate decomposition

Components are quotients by weak graph connectivity, rather than an assumed
partition with an assumed independence certificate. Both restriction and
assembly of trajectory constraints are proved from the supplied map f.
-/
namespace OneRing.Components
open Function Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- Weak functional-graph connectivity as an equivalence relation. -/
def componentSetoid (f : V → V) : Setoid V where
  r := Kernel.SameComponent f
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- The actual quotient set of weak components. -/
abbrev Component (f : V → V) := Quotient (componentSetoid f)

noncomputable instance (f : V → V) : Fintype (Component f) := Fintype.ofFinite _
noncomputable instance (f : V → V) : DecidableEq (Component f) := Classical.decEq _

/-- Component containing a supplied vertex. -/
def componentOf (f : V → V) (v : V) : Component f := Quotient.mk (componentSetoid f) v

omit [Fintype V] [DecidableEq V] in
lemma componentOf_eq_iff (f : V → V) (v w : V) :
    componentOf f v = componentOf f w ↔ Kernel.SameComponent f v w :=
  Quotient.eq

omit [Fintype V] [DecidableEq V] in
lemma componentOf_map (f : V → V) (v : V) : componentOf f (f v) = componentOf f v := by
  apply Quotient.sound
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl)

omit [Fintype V] [DecidableEq V] in
lemma componentOf_iterate (f : V → V) (n : ℕ) (v : V) :
    componentOf f (f^[n] v) = componentOf f v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', componentOf_map, ih]

/-- Local vertices are exactly the fibre over the quotient component. -/
abbrev LocalVertex (f : V → V) (c : Component f) := {v // componentOf f v = c}

noncomputable instance (f : V → V) (c : Component f) : Fintype (LocalVertex f c) := inferInstance

instance (f : V → V) (c : Component f) : Nonempty (LocalVertex f c) := by
  induction c using Quotient.inductionOn with
  | h v => exact ⟨⟨v, rfl⟩⟩

/-- The supplied total map restricted to its own weak component. -/
def localNext (f : V → V) (c : Component f) : LocalVertex f c → LocalVertex f c :=
  fun v => ⟨f v.val, (componentOf_map f v.val).trans v.property⟩

omit [Fintype V] [DecidableEq V] in
@[simp] lemma localNext_val (f : V → V) (c : Component f) (v : LocalVertex f c) :
    (localNext f c v).val = f v.val := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma localNext_iterate_val (f : V → V) (c : Component f)
    (n : ℕ) (v : LocalVertex f c) :
    ((localNext f c)^[n] v).val = f^[n] v.val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', localNext_val, ih]

omit [Fintype V] [DecidableEq V] in
/-- Restricting to the quotient fibre really produces a connected component. -/
theorem localNext_connected (f : V → V) (c : Component f)
    (v w : LocalVertex f c) : Kernel.SameComponent (localNext f c) v w := by
  have hc : Kernel.SameComponent f v.val w.val :=
    (componentOf_eq_iff f v.val w.val).mp (v.property.trans w.property.symm)
  obtain ⟨i, j, hij⟩ := Kernel.sameComponent_coalesces f hc
  have heq : (localNext f c)^[i] v = (localNext f c)^[j] w := by
    apply Subtype.ext
    simpa only [localNext_iterate_val] using hij
  have hv := EndpointDeletion.sameComponent_iterate (localNext f c) v i
  have hw := EndpointDeletion.sameComponent_iterate (localNext f c) w j
  rw [heq] at hv
  exact Relation.EqvGen.trans _ _ _ hv (Relation.EqvGen.symm _ _ hw)

omit [Fintype V] [DecidableEq V] in
/-- Periodicity is unchanged by restricting to the true component. -/
theorem local_periodic_iff (f : V → V) (c : Component f) (v : LocalVertex f c) :
    v ∈ Function.periodicPts (localNext f c) ↔ v.val ∈ Function.periodicPts f := by
  constructor
  · rintro ⟨n, hn, heq⟩
    refine ⟨n, hn, ?_⟩
    have h := congrArg Subtype.val heq
    simpa only [localNext_iterate_val] using h
  · rintro ⟨n, hn, heq⟩
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    simpa only [localNext_iterate_val] using heq

/-- Restriction of a vector to an actual component. -/
def restrict {R : Type*} (f : V → V) (c : Component f) (x : V → R) : LocalVertex f c → R :=
  fun v => x v.val

/-- Assembly of one vector per actual component. -/
def assemble {R : Type*} (f : V → V) (x : ∀ c : Component f, LocalVertex f c → R) : V → R :=
  fun v => x (componentOf f v) ⟨v, rfl⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem restrict_assemble {R : Type*} (f : V → V)
    (x : ∀ c : Component f, LocalVertex f c → R) (c : Component f) :
    restrict f c (assemble f x) = x c := by
  funext v
  rcases v with ⟨v, hv⟩
  cases hv
  rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem assemble_restrict {R : Type*} (f : V → V) (x : V → R) :
    assemble f (fun c => restrict f c x) = x := rfl

/-- Each power of the push-forward has no coefficients across components. -/
theorem push_iterate_restrict {R : Type*} [AddCommMonoid R]
    (f : V → V) (c : Component f) (n : ℕ) (x : V → R) (v : LocalVertex f c) :
    OneRing.push ((localNext f c)^[n]) (restrict f c x) v =
      OneRing.push (f^[n]) x v.val := by
  classical
  unfold OneRing.push
  simp only [Subtype.ext_iff, localNext_iterate_val, restrict]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w => componentOf f w = c))
    (by intro w; simp) (fun w => if f^[n] w = v.val then x w else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : componentOf f w = c
  · simp [hw]
  · have hn : f^[n] w ≠ v.val := by
      intro heq
      apply hw
      rw [← componentOf_iterate f n w, heq, v.property]
    simp [hw, hn]

/-- Block diagonality of the actual finite-horizon trajectory operator. -/
theorem orbitSum_restrict {R : Type*} [AddCommMonoid R]
    (f : V → V) (c : Component f) (T : ℕ) (x : V → R) (v : LocalVertex f c) :
    OneRing.orbitSum (localNext f c) T (restrict f c x) v =
      OneRing.orbitSum f T x v.val := by
  simp only [OneRing.orbitSum, push_iterate_restrict]

/-- Every core certificate restricts faithfully to every actual component. -/
theorem coreCertificate_restrict {R : Type*} [AddCommMonoid R] [LE R]
    (f : V → V) (T : ℕ) (a m g h : V → R)
    (hc : CoreCertificate f T a m g h) (c : Component f) :
    CoreCertificate (localNext f c) T (restrict f c a) (restrict f c m)
      (restrict f c g) (restrict f c h) := by
  refine ⟨fun v => hc.1 v.val, fun v => hc.2.1 v.val, fun v => hc.2.2.1 v.val, ?_, ?_⟩
  · intro v
    have hp := push_iterate_restrict f c 1 g v
    simp only [Function.iterate_one] at hp
    rw [hp]
    exact hc.2.2.2.1 v.val
  · intro v
    rw [orbitSum_restrict]
    exact hc.2.2.2.2 v.val

/-- Conversely, all local constraints imply the original global constraints. -/
theorem coreCertificate_iff_components {R : Type*} [AddCommMonoid R] [LE R]
    (f : V → V) (T : ℕ) (a m g h : V → R) :
    CoreCertificate f T a m g h ↔
      ∀ c : Component f, CoreCertificate (localNext f c) T
        (restrict f c a) (restrict f c m) (restrict f c g) (restrict f c h) := by
  constructor
  · exact fun hc => coreCertificate_restrict f T a m g h hc
  · intro hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v; exact (hc (componentOf f v)).1 ⟨v, rfl⟩
    · intro v; exact (hc (componentOf f v)).2.1 ⟨v, rfl⟩
    · intro v; exact (hc (componentOf f v)).2.2.1 ⟨v, rfl⟩
    · intro v
      have ht := (hc (componentOf f v)).2.2.2.1 ⟨v, rfl⟩
      have hp := push_iterate_restrict f (componentOf f v) 1 g ⟨v, rfl⟩
      simp only [Function.iterate_one] at hp
      rwa [hp] at ht
    · intro v
      have ht := (hc (componentOf f v)).2.2.2.2 ⟨v, rfl⟩
      rwa [orbitSum_restrict] at ht

omit [Fintype V] [DecidableEq V] in
/-- The endpoint condition has no cross-component interaction either. -/
theorem endpointQuota_iff_components (f : V → V) (a h : V → ℕ) :
    EndpointDeletion.EndpointQuota f a h ↔
      ∀ c : Component f, EndpointDeletion.EndpointQuota (localNext f c)
        (restrict f c a) (restrict f c h) := by
  constructor
  · intro hq c y hy hay
    obtain ⟨v, hvh, hvp, hyv⟩ := hq y.val ((local_periodic_iff f c y).mp hy) hay
    have hvc : componentOf f v = c :=
      ((componentOf_eq_iff f y.val v).mpr hyv).symm.trans y.property
    refine ⟨⟨v, hvc⟩, hvh, ?_, localNext_connected f c y ⟨v, hvc⟩⟩
    exact (local_periodic_iff f c ⟨v, hvc⟩).mpr hvp
  · intro hq y hy hay
    let c := componentOf f y
    let yl : LocalVertex f c := ⟨y, rfl⟩
    obtain ⟨v, hvh, hvp, _⟩ := hq c yl ((local_periodic_iff f c yl).mpr hy) hay
    refine ⟨v.val, hvh, (local_periodic_iff f c v).mp hvp, ?_⟩
    exact (componentOf_eq_iff f y v.val).mp v.property.symm

omit [DecidableEq V] in
/-- Exact cycle quotas are preserved and reflected by component restriction. -/
theorem cycleQuota_iff_components (f : V → V) (a h : V → ℕ) :
    EndpointDeletion.CycleQuota f a h ↔
      ∀ c : Component f, EndpointDeletion.CycleQuota (localNext f c)
        (restrict f c a) (restrict f c h) := by
  simp_rw [EndpointDeletion.cycleQuota_iff_endpointQuota]
  exact endpointQuota_iff_components f a h

#print axioms localNext_connected
#print axioms coreCertificate_iff_components
#print axioms cycleQuota_iff_components

end OneRing.Components
