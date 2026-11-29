import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# Signed circulations on finite functional graphs

This file proves the kernel statement needed by the capacity reduction directly
from finite functional-graph conservation. No rank or kernel hypothesis is
assumed. In particular the coefficients are allowed to have either sign.
-/

open scoped BigOperators
open Function

namespace OneRing.Kernel

attribute [local instance] Classical.propDecidable

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Push-forward of a signed vector under a finite total map. -/
def push (f : V → V) (x : V → R) (v : V) : R :=
  ∑ u, if f u = v then x u else 0

/-- Reachability by zero or more forward edges. -/
def Reaches (f : V → V) (u v : V) : Prop := ∃ n : ℕ, f^[n] u = v

/-- Ordinary weak connectivity in the directed functional graph. -/
def SameComponent (f : V → V) : V → V → Prop :=
  Relation.EqvGen (fun u v => f u = v)

omit [Fintype V] [DecidableEq V] in
lemma reaches_self (f : V → V) (v : V) : Reaches f v v := ⟨0, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma reaches_succ_iff (f : V → V) (v : V)
    (hnp : v ∉ periodicPts f) (u : V) :
    Reaches f (f u) v ↔ Reaches f u v ∧ u ≠ v := by
  constructor
  · rintro ⟨n, hn⟩
    have hs : f^[n + 1] u = v := by simpa [iterate_succ_apply] using hn
    refine ⟨⟨n + 1, hs⟩, ?_⟩
    intro huv
    subst u
    exact hnp ⟨n + 1, Nat.succ_pos n, hs⟩
  · rintro ⟨⟨n, hn⟩, hne⟩
    cases n with
    | zero => exact False.elim (hne hn)
    | succ n => exact ⟨n, by simpa [iterate_succ_apply] using hn⟩

/-- Summing a push-forward over any subset is summing the original vector
    over its preimage. This works for signed coefficients. -/
lemma sum_push_indicator (f : V → V) (x : V → R) (p : V → Prop)
    [DecidablePred p] :
    (∑ v, if p v then push f x v else 0) =
      ∑ u, if p (f u) then x u else 0 := by
  classical
  calc
    _ = ∑ v, ∑ u, if p v ∧ f u = v then x u else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hp : p v <;> simp [hp, push]
    _ = ∑ u, ∑ v, if p v ∧ f u = v then x u else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_eq_single (f u)]
      · simp
      · intro v hv hne
        simp [Ne.symm hne]
      · simp

/-- Every signed invariant vector vanishes away from the directed cycles.

The proof uses the finite set of ancestors of a nonperiodic vertex as a cut.
All its vertices except that vertex map back into the cut. Conservation across
that cut forces the remaining outgoing coefficient to be zero. -/
theorem invariant_zero_off_periodic (f : V → V) (x : V → R)
    (hx : ∀ v, push f x v = x v) (v : V) (hnp : v ∉ periodicPts f) :
    x v = 0 := by
  classical
  have hsum := sum_push_indicator f x (fun u => Reaches f u v)
  simp only [hx] at hsum
  have hleft :
      (∑ u, if Reaches f u v then x u else 0) =
      (∑ u ∈ Finset.univ.erase v, if Reaches f u v then x u else 0) + x v := by
    rw [← Finset.sum_erase_add (s := (Finset.univ : Finset V))
      (f := fun u => if Reaches f u v then x u else 0) (Finset.mem_univ v)]
    simp [reaches_self]
  have hright :
      (∑ u, if Reaches f (f u) v then x u else 0) =
      ∑ u ∈ Finset.univ.erase v, if Reaches f u v then x u else 0 := by
    rw [← Finset.sum_erase_add (s := (Finset.univ : Finset V))
      (f := fun u => if Reaches f (f u) v then x u else 0) (Finset.mem_univ v)]
    have hv : ¬ Reaches f (f v) v := by
      simp [reaches_succ_iff f v hnp v]
    simp only [hv, if_false, add_zero]
    apply Finset.sum_congr rfl
    intro u hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    simp [reaches_succ_iff f v hnp u, huv]
  rw [hleft, hright] at hsum
  exact add_left_cancel (hsum.trans (add_zero _).symm)

/-- On a directed cycle an invariant signed vector is constant along the map. -/
theorem invariant_apply_eq (f : V → V) (x : V → R)
    (hx : ∀ v, push f x v = x v) (v : V) (hv : v ∈ periodicPts f) :
    x (f v) = x v := by
  rw [← hx (f v)]
  unfold push
  rw [Finset.sum_eq_single v]
  · simp
  · intro u hu huv
    by_cases hfu : f u = f v
    · have hup : u ∉ periodicPts f := by
        intro hup
        exact huv ((bijOn_periodicPts f).injOn hup hv hfu)
      simp [hfu, invariant_zero_off_periodic f x hx u hup]
    · simp [hfu]
  · simp

/-- Constancy persists around any number of complete or partial turns. -/
theorem invariant_iterate_eq (f : V → V) (x : V → R)
    (hx : ∀ v, push f x v = x v) (v : V) (hv : v ∈ periodicPts f) (n : ℕ) :
    x (f^[n] v) = x v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    have hper : f^[n] v ∈ periodicPts f := by
      rcases hv with ⟨k, hk, hv⟩
      exact ⟨k, hk, hv.apply_iterate n⟩
    rw [invariant_apply_eq f x hx _ hper, ih]

end OneRing.Kernel

namespace OneRing.Kernel

attribute [local instance] Classical.propDecidable

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

omit [Fintype V] [DecidableEq V] in
/-- Weakly connected vertices have forward orbits that meet. -/
theorem sameComponent_coalesces (f : V → V) {u v : V}
    (h : SameComponent f u v) : ∃ i j : ℕ, f^[i] u = f^[j] v := by
  induction h with
  | rel u v huv => exact ⟨1, 0, by simpa using huv⟩
  | refl u => exact ⟨0, 0, rfl⟩
  | symm u v _ ih =>
    rcases ih with ⟨i, j, hij⟩
    exact ⟨j, i, hij.symm⟩
  | trans u v w _ _ ihuv ihvw =>
    rcases ihuv with ⟨i, j, hij⟩
    rcases ihvw with ⟨k, l, hkl⟩
    refine ⟨k + i, j + l, ?_⟩
    calc
      f^[k + i] u = f^[k] (f^[i] u) := iterate_add_apply f k i u
      _ = f^[k] (f^[j] v) := congrArg (f^[k]) hij
      _ = f^[j] (f^[k] v) := by rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
      _ = f^[j] (f^[l] w) := congrArg (f^[j]) hkl
      _ = f^[j + l] w := (iterate_add_apply f j l w).symm

omit [DecidableEq V] in
/-- No cycle existence assumption is needed: finiteness produces a periodic
    point on the forward orbit of any given vertex. -/
theorem exists_reachable_periodic (f : V → V) (v : V) :
    ∃ c, Reaches f v c ∧ c ∈ periodicPts f := by
  obtain ⟨m, n, heq, hne⟩ :
      ∃ m n, f^[m] v = f^[n] v ∧ m ≠ n := by
    simpa [Function.Injective] using
      (not_injective_infinite_finite (fun n : ℕ => f^[n] v))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨f^[m] v, ⟨m, rfl⟩, n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    change f^[n - m] (f^[m] v) = f^[m] v
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  · refine ⟨f^[n] v, ⟨n, rfl⟩, m - n, Nat.sub_pos_of_lt hgt, ?_⟩
    change f^[m - n] (f^[n] v) = f^[n] v
    rw [← iterate_add_apply, Nat.sub_add_cancel hgt.le]
    exact heq

/-- Periodic coefficients agree everywhere in one weak component. -/
theorem invariant_eq_on_component_cycles (f : V → V) (x : V → R)
    (hx : ∀ v, push f x v = x v) {u v : V}
    (hu : u ∈ periodicPts f) (hv : v ∈ periodicPts f)
    (hc : SameComponent f u v) : x u = x v := by
  obtain ⟨i, j, hij⟩ := sameComponent_coalesces f hc
  calc
    x u = x (f^[i] u) := (invariant_iterate_eq f x hx u hu i).symm
    _ = x (f^[j] v) := congrArg x hij
    _ = x v := invariant_iterate_eq f x hx v hv j

/-- The forward-conservation kernel on one nonempty weak functional component
    is precisely the scalar multiples of its periodic-point indicator. -/
theorem functional_kernel_forward [Nonempty V]
    (f : V → V) (connected : ∀ u v, SameComponent f u v)
    (x : V → R) (hx : ∀ v, push f x v = x v) :
    ∃ c, c ∈ periodicPts f ∧
      ∀ v, x v = if v ∈ periodicPts f then x c else 0 := by
  classical
  obtain ⟨c, _, hc⟩ := exists_reachable_periodic f (Classical.arbitrary V)
  refine ⟨c, hc, ?_⟩
  intro v
  by_cases hv : v ∈ periodicPts f
  · simp only [hv, if_true]
    exact invariant_eq_on_component_cycles f x hx hv hc (connected v c)
  · simp only [hv, if_false]
    exact invariant_zero_off_periodic f x hx v hv

/-- A scalar times the periodic-point indicator is always a circulation,
    whether the functional graph has one component or several. -/
theorem push_periodic_indicator (f : V → V) (c : R) (v : V) :
    push f (fun u => if u ∈ periodicPts f then c else 0) v =
      if v ∈ periodicPts f then c else 0 := by
  classical
  unfold push
  by_cases hv : v ∈ periodicPts f
  · obtain ⟨u, hu, hfu⟩ := (bijOn_periodicPts f).surjOn hv
    rw [Finset.sum_eq_single u]
    · simp [hv, hu, hfu]
    · intro w hw hwu
      by_cases hfw : f w = v
      · have hwp : w ∉ periodicPts f := by
          intro hwp
          exact hwu ((bijOn_periodicPts f).injOn hwp hu (hfw.trans hfu.symm))
        simp [hfw, hwp]
      · simp [hfw]
    · simp
  · simp only [hv, if_false]
    apply Finset.sum_eq_zero
    intro u hu
    by_cases hfu : f u = v
    · have hup : u ∉ periodicPts f := by
        rintro ⟨n, hn, hp⟩
        apply hv
        rw [← hfu]
        exact ⟨n, hn, hp.apply⟩
      simp [hfu, hup]
    · simp [hfu]

/-- Exact kernel characterisation, including the converse. -/
theorem functional_kernel_iff [Nonempty V]
    (f : V → V) (connected : ∀ u v, SameComponent f u v) (x : V → R) :
    (∀ v, push f x v = x v) ↔
      ∃ c : R, ∀ v, x v = if v ∈ periodicPts f then c else 0 := by
  classical
  constructor
  · intro hx
    obtain ⟨v, hv, heq⟩ := functional_kernel_forward f connected x hx
    exact ⟨x v, heq⟩
  · rintro ⟨c, hc⟩ v
    have heq : x = fun u => if u ∈ periodicPts f then c else 0 := funext hc
    rw [heq]
    exact push_periodic_indicator f c v

end OneRing.Kernel

namespace OneRing.Kernel

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- The periodic points in a weak component lie on one and the same actual
    directed orbit. This identifies the indicator used above with the paper's
    target cycle, without an assumed cycle decomposition. -/
theorem periodic_sameComponent_reaches (f : V → V) {u v : V}
    (hu : u ∈ periodicPts f) (hv : v ∈ periodicPts f)
    (hc : SameComponent f u v) : Reaches f u v := by
  obtain ⟨i, j, hij⟩ := sameComponent_coalesces f hc
  have horbit : periodicOrbit f u = periodicOrbit f v := by
    calc
      periodicOrbit f u = periodicOrbit f (f^[i] u) :=
        (periodicOrbit_apply_iterate_eq hu i).symm
      _ = periodicOrbit f (f^[j] v) := congrArg (periodicOrbit f) hij
      _ = periodicOrbit f v := periodicOrbit_apply_iterate_eq hv j
  apply (mem_periodicOrbit_iff hu).mp
  rw [horbit]
  exact self_mem_periodicOrbit hv

/-- Choosing any periodic root in a weak component identifies the target
    cycle as exactly its forward orbit. -/
theorem periodic_iff_reaches_root (f : V → V)
    (connected : ∀ u v, SameComponent f u v) {root : V}
    (hr : root ∈ periodicPts f) (v : V) :
    v ∈ periodicPts f ↔ Reaches f root v := by
  constructor
  · intro hv
    exact periodic_sameComponent_reaches f hr hv (connected root v)
  · rintro ⟨n, rfl⟩
    rcases hr with ⟨k, hk, hr⟩
    exact ⟨k, hk, hr.apply_iterate n⟩

end OneRing.Kernel
