import OneRing.Core
import OneRing.EndpointDeletion
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-!
# A derived cumulative potential on a single directed cycle

For a transitive finite permutation, every real vector whose total mass is
an integer is a real potential difference plus an integer vector. The
integer vector is supported at one chosen root. No potential or coboundary
representation is assumed. The potential is an explicit weighted orbit sum.
-/

namespace OneRing.CycleRounding

open Function
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Orbit transitivity supplies the paper's weak-component connectedness. -/
theorem transitive_permutation_connected (f : Equiv.Perm V)
    (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v) :
    ∀ u v, Kernel.SameComponent (f : V → V) u v := by
  intro u v
  obtain ⟨n, rfl⟩ := transitive u v
  exact EndpointDeletion.sameComponent_iterate f u n

omit [DecidableEq V] in
/-- Every label of a finite permutation is periodic. -/
theorem permutation_all_periodic (f : Equiv.Perm V) (v : V) :
    v ∈ periodicPts (f : V → V) := f.injective.mem_periodicPts v

omit [DecidableEq V] in
/-- A transitive permutation has exactly one target cycle, containing all labels. -/
theorem transitive_cycleVertices_eq_univ (f : Equiv.Perm V)
    (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v) (y : V) :
    EndpointDeletion.cycleVertices (f : V → V) y = Finset.univ := by
  classical
  ext v
  simp [EndpointDeletion.cycleVertices, permutation_all_periodic f v,
    transitive_permutation_connected f transitive y v]

omit [DecidableEq V] in
/-- The paper's connected pure-cycle description yields the permutation
representation used by the rounding proof, with no extra assumption. -/
theorem connected_periodic_exists_transitive_perm (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v)
    (periodic : ∀ v, v ∈ periodicPts f) :
    ∃ p : Equiv.Perm V, (p : V → V) = f ∧
      ∀ u v, ∃ n, (p : V → V)^[n] u = v := by
  have hinj : Function.Injective f :=
    Function.injective_iff_periodicPts_eq_univ.mpr (Set.eq_univ_of_forall periodic)
  let p : Equiv.Perm V := Equiv.ofBijective f
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨p, rfl, ?_⟩
  intro u v
  exact Kernel.periodic_sameComponent_reaches f (periodic u) (periodic v) (connected u v)

omit [DecidableEq V] in
/-- Traversing a least-period orbit of a transitive permutation enumerates
every label exactly once. -/
theorem transitive_orbit_bijective (f : Equiv.Perm V)
    (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v) (v : V) :
    Function.Bijective (fun i : Fin (minimalPeriod (f : V → V) v) =>
      (f : V → V)^[i.val] v) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij
  · intro y
    obtain ⟨n, hn⟩ := transitive v y
    have hp := minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts v)
    refine ⟨⟨n % minimalPeriod (f : V → V) v, Nat.mod_lt _ hp⟩, ?_⟩
    exact ((isPeriodicPt_minimalPeriod (f : V → V) v).iterate_mod_apply n).trans hn

omit [DecidableEq V] in
theorem transitive_minimalPeriod_eq_card (f : Equiv.Perm V)
    (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v) (v : V) :
    minimalPeriod (f : V → V) v = Fintype.card V := by
  simpa using Fintype.card_congr
    (Equiv.ofBijective _ (transitive_orbit_bijective f transitive v))

omit [DecidableEq V] in
/-- Every full orbit sums the vector exactly once, independently of the start. -/
theorem transitive_orbit_sum (f : Equiv.Perm V)
    (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v)
    (q : V → ℝ) (v : V) :
    (∑ j ∈ Finset.range (Fintype.card V), q ((f : V → V)^[j] v)) = ∑ y, q y := by
  let e := Equiv.ofBijective _ (transitive_orbit_bijective f transitive v)
  have hs : (∑ i : Fin (minimalPeriod (f : V → V) v), q ((f : V → V)^[i.val] v)) =
      ∑ y, q y := e.sum_comp q
  have heq := Fin.sum_univ_eq_sum_range (fun j => q ((f : V → V)^[j] v))
    (minimalPeriod (f : V → V) v)
  rw [heq, transitive_minimalPeriod_eq_card f transitive v] at hs
  exact hs

omit [Fintype V] [DecidableEq V] in
/-- Finite summation by parts, in the exact form used by the orbit potential. -/
theorem weighted_differences (a : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ) * (a (j+1)-a j)) =
      (k : ℝ) * a k - ∑ j ∈ Finset.range k, a (j+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- An explicit real potential for a zero-total vector. -/
noncomputable def zeroTotalPotential (f : Equiv.Perm V) (q : V → ℝ) (v : V) : ℝ :=
  (∑ j ∈ Finset.range (Fintype.card V),
    (j : ℝ) * q ((f : V → V)^[j+1] v)) / (Fintype.card V : ℝ)

omit [DecidableEq V] in
theorem zeroTotalPotential_difference [Nonempty V] (f : Equiv.Perm V)
    (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v)
    (q : V → ℝ) (hq : ∑ v, q v = 0) (v : V) :
    zeroTotalPotential f q v - zeroTotalPotential f q (f.symm v) = q v := by
  have hk : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (f : V → V)^[Fintype.card V] v = v := by
    rw [← transitive_minimalPeriod_eq_card f transitive v]
    exact isPeriodicPt_minimalPeriod (f : V → V) v
  have hs : (∑ j ∈ Finset.range (Fintype.card V), q ((f : V → V)^[j+1] v)) = 0 := by
    simp_rw [Function.iterate_succ_apply]
    rw [transitive_orbit_sum f transitive q (f v), hq]
  have hprev : (∑ j ∈ Finset.range (Fintype.card V),
      (j : ℝ) * q ((f : V → V)^[j+1] (f.symm v))) =
      ∑ j ∈ Finset.range (Fintype.card V), (j : ℝ) * q ((f : V → V)^[j] v) := by
    simp only [Function.iterate_succ_apply, Equiv.apply_symm_apply]
  unfold zeroTotalPotential
  rw [hprev, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [weighted_differences (fun j => q ((f : V → V)^[j] v)), hp, hs, sub_zero]
  exact mul_div_cancel_left₀ (q v) hk

/-- A single directed cycle with integer total endpoint mass admits a
potential whose error vector is integer and supported at one root. This
is the existence step needed for simultaneous floor rounding. -/
theorem integer_total_cumulative_potential [Nonempty V] (f : Equiv.Perm V)
    (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v)
    (h : V → ℝ) (H : ℤ) (hsum : ∑ v, h v = (H : ℝ)) :
    ∃ s : V → ℝ, ∃ z : V → ℤ,
      (∀ v, h v = s v - s (f.symm v) + (z v : ℝ)) ∧
      (∑ v, z v = H) := by
  classical
  let root : V := Classical.arbitrary V
  let z : V → ℤ := fun v => if v = root then H else 0
  let q : V → ℝ := fun v => h v - (z v : ℝ)
  have hz : ∑ v, z v = H := by simp [z]
  have hq : ∑ v, q v = 0 := by
    simp only [q, Finset.sum_sub_distrib, ← Int.cast_sum, hz, hsum, sub_self]
  refine ⟨zeroTotalPotential f q, z, ?_, hz⟩
  intro v
  rw [zeroTotalPotential_difference f transitive q hq]
  simp [q]

#print axioms transitive_minimalPeriod_eq_card
#print axioms zeroTotalPotential_difference
#print axioms integer_total_cumulative_potential

end OneRing.CycleRounding
