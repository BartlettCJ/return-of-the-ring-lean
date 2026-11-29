import OneRing.GraphKernelBase
import Mathlib.Tactic

/-! Nonnegative unit routes between periodic vertices in one component. -/
namespace OneRing.GeneralAggregate
open Function Matrix
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

lemma cycle_nonneg_int (f : V → V) (e : BaseArc V) :
    (0 : ℤ) ≤ Kernel.cycleVector f e := by
  rcases Kernel.cycleVector_binary (R := ℤ) f e with h | h <;> simp [h]

def walkCap (f : V → V) (p : V) (n : ℕ) (e : BaseArc V) : ℤ :=
  ∑ t ∈ Finset.range n, if e = .cap (f^[t] p) then 1 else 0

omit [Fintype V] in
lemma walkCap_nonneg (f : V → V) (p : V) (n : ℕ) (e : BaseArc V) :
    0 ≤ walkCap f p n e := by
  apply Finset.sum_nonneg
  intro t ht
  split_ifs <;> omega

lemma walkCap_boundary (f : V → V) (p : V) (n : ℕ) (w : Vertex V) :
    (Kernel.incidence f *ᵥ walkCap f p n) w =
      (if Vertex.J (f^[n] p) = w then 1 else 0) - (if Vertex.J p = w then 1 else 0) := by
  induction n with
  | zero => simp [walkCap, Matrix.mulVec, dotProduct]
  | succ n ih =>
    have heq : walkCap f p (n+1) = walkCap f p n +
        (fun e => if e = .cap (f^[n] p) then 1 else 0) := by
      ext e
      simp only [walkCap, Finset.sum_range_succ, Pi.add_apply]
    rw [heq, Matrix.mulVec_add, Pi.add_apply, ih]
    have hd : (Kernel.incidence f *ᵥ
        (fun e => if e = BaseArc.cap (f^[n] p) then (1 : ℤ) else 0)) w =
        Kernel.incidence f w (.cap (f^[n] p)) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hd]
    simp only [Kernel.incidence, Kernel.head, Kernel.tail, iterate_succ_apply']
    omega

lemma walkCap_le_cycle (f : V → V) (p : V) (hp : p ∈ periodicPts f)
    (n : ℕ) (hn : n ≤ minimalPeriod f p) (e : BaseArc V) :
    walkCap f p n e ≤ Kernel.cycleVector f e := by
  classical
  cases e with
  | mat v => simp [walkCap, Kernel.cycleVector]
  | dem v => simp [walkCap, Kernel.cycleVector]
  | cap v =>
    by_cases hex : ∃ t ∈ Finset.range n, f^[t] p = v
    · obtain ⟨t, ht, htv⟩ := hex
      have hv : v ∈ periodicPts f := by
        rw [← htv]
        obtain ⟨k, hk, hpk⟩ := hp
        exact ⟨k, hk, hpk.apply_iterate t⟩
      have heq : walkCap f p n (.cap v) = 1 := by
        unfold walkCap
        rw [Finset.sum_eq_single t]
        · simp [htv]
        · intro s hs hst
          have hne : f^[s] p ≠ v := by
            intro hsv
            have he := iterate_injOn_Iio_minimalPeriod
              (lt_of_lt_of_le (Finset.mem_range.mp hs) hn)
              (lt_of_lt_of_le (Finset.mem_range.mp ht) hn) (hsv.trans htv.symm)
            exact hst he
          simp only [BaseArc.cap.injEq, if_neg (Ne.symm hne)]
        · exact fun h => (h ht).elim
      simp [heq, Kernel.cycleVector, hv]
    · have heq : walkCap f p n (.cap v) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        have hne : f^[t] p ≠ v := fun h => hex ⟨t, ht, h⟩
        simp only [BaseArc.cap.injEq, if_neg (Ne.symm hne)]
      rw [heq]
      exact cycle_nonneg_int f (.cap v)

/-- A path with no repeated cycle edge, including the empty path at the root. -/
theorem exists_unit_route (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v)
    (y p : V) (hy : y ∈ periodicPts f) (hp : p ∈ periodicPts f) :
    ∃ r : BaseArc V → ℤ,
      (∀ e, 0 ≤ r e ∧ r e ≤ Kernel.cycleVector f e) ∧
      (∀ w, (Kernel.incidence f *ᵥ r) w =
        (if Vertex.J y = w then 1 else 0) - (if Vertex.J p = w then 1 else 0)) ∧
      (p = y → r = 0) := by
  classical
  by_cases hpy : p = y
  · subst p
    exact ⟨0, fun e => ⟨le_rfl, cycle_nonneg_int f e⟩,
      by intro w; simp, fun _ => rfl⟩
  · obtain ⟨n, hn⟩ := Kernel.periodic_sameComponent_reaches f hp hy (connected p y)
    let k := n % minimalPeriod f p
    have hk : k < minimalPeriod f p :=
      Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hp)
    have hky : f^[k] p = y :=
      ((isPeriodicPt_minimalPeriod f p).iterate_mod_apply n).trans hn
    refine ⟨walkCap f p k, fun e => ⟨walkCap_nonneg f p k e,
      walkCap_le_cycle f p hp k hk.le e⟩, ?_, fun h => (hpy h).elim⟩
    intro w
    rw [walkCap_boundary, hky]

/-- Choose the unit route only on the cycle; all other columns are zero. -/
noncomputable def route (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v)
    (y : V) (hy : y ∈ periodicPts f) (p : V) : BaseArc V → ℤ :=
  if hp : p ∈ periodicPts f then
    Classical.choose (exists_unit_route f connected y p hy hp)
  else 0

lemma route_bounds (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (y : V) (hy : y ∈ periodicPts f) (p : V) (e : BaseArc V) :
    0 ≤ route f connected y hy p e ∧
      route f connected y hy p e ≤ Kernel.cycleVector f e := by
  classical
  unfold route
  split_ifs with hp
  · exact (Classical.choose_spec (exists_unit_route f connected y p hy hp)).1 e
  · exact ⟨le_rfl, cycle_nonneg_int f e⟩

lemma route_boundary (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (y : V) (hy : y ∈ periodicPts f) (p : V) (hp : p ∈ periodicPts f) (w : Vertex V) :
    (Kernel.incidence f *ᵥ route f connected y hy p) w =
      (if Vertex.J y = w then 1 else 0) - (if Vertex.J p = w then 1 else 0) := by
  classical
  simpa only [route, dif_pos hp] using
    (Classical.choose_spec (exists_unit_route f connected y p hy hp)).2.1 w

lemma route_self (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (y : V) (hy : y ∈ periodicPts f) : route f connected y hy y = 0 := by
  classical
  simpa only [route, dif_pos hy] using
    (Classical.choose_spec (exists_unit_route f connected y y hy hy)).2.2 rfl

#print axioms exists_unit_route
#print axioms route_boundary
end OneRing.GeneralAggregate
