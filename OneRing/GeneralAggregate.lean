import OneRing.GeneralAggregateUnit
import OneRing.CoreConvex
import OneRing.AggregateComponents
import OneRing.ComponentDecision

/-!
# Aggregate real-to-natural integrality at every horizon

The connected endpoint quota is obtained by common-gate rerouting and
strict unit excess rounding. The existing component machinery then
assembles the full numeric certificate and single-circle host.
-/
namespace OneRing.GeneralAggregate
open Function Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The endpoint case of Theorem A, with arbitrary incoming trees and
arbitrary phases for the selected jumps onto the cycle. -/
theorem integer_core_with_endpoint_quota [Nonempty V]
    (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (T : ℕ) (a m : V → ℕ) (g h : V → ℝ)
    (hc : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h)
    (S : Finset V) (hheads : ∀ v ∈ S, f^[T+1] v ∈ periodicPts f)
    (hquota : 1 ≤ ∑ v ∈ S, h v) :
    ∃ gi hi : V → ℕ, CoreCertificate f T a m gi hi ∧ 1 ≤ ∑ v ∈ S, hi v := by
  obtain ⟨g₀, h₀, hc₀⟩ := (unforced_real_iff_natural f connected T a m).mp ⟨g, h, hc⟩
  by_cases hbase : 1 ≤ ∑ v ∈ S, h₀ v
  · exact ⟨g₀, h₀, hc₀, hbase⟩
  have hzero : (∑ v ∈ S, h₀ v) = 0 := by omega
  have hzeroR : (∑ v ∈ S, (h₀ v : ℝ)) = 0 := by exact_mod_cast hzero
  let H := ∑ v ∈ S, h v
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hquota
  let c : ℝ := 1 / H
  have hcpos : 0 ≤ c := le_of_lt (one_div_pos.mpr hH)
  have hcle : c ≤ 1 := (div_le_one hH).mpr hquota
  let g' : V → ℝ := fun v => (1-c)*(g₀ v : ℝ)+c*g v
  let h' : V → ℝ := fun v => (1-c)*(h₀ v : ℝ)+c*h v
  have hc' : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g' h' :=
    coreCertificate_convex_combination f T _ _ _ _ g h c hcpos hcle
      ((coreCertificate_nat_real f T a m g₀ h₀).mpr hc₀) hc
  have hm : (∑ v ∈ S, h' v) = 1 := by
    simp only [h', Finset.sum_add_distrib, ← Finset.mul_sum, hzeroR, mul_zero, zero_add]
    exact one_div_mul_cancel (ne_of_gt hH)
  exact Gate.integer_core_of_unit_mass f connected T a m g' h' hc' S hheads hm

/-- The new connected lemma: the real aggregate cycle quota yields a
natural core with a full endpoint unit at some periodic vertex. -/
theorem connected_cycle_endpoint [Nonempty V]
    (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (T : ℕ) (a m : V → ℕ) (g h : V → ℝ)
    (hc : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h)
    (y : V) (hquota : 1 ≤ ∑ v ∈ EndpointDeletion.cycleVertices f y, h v) :
    ∃ gi hi : V → ℕ, CoreCertificate f T a m gi hi ∧
      ∃ v, v ∈ periodicPts f ∧ 1 ≤ hi v := by
  classical
  let S := EndpointDeletion.cycleVertices f y
  have hheads : ∀ v ∈ S, f^[T+1] v ∈ periodicPts f := by
    intro v hv
    obtain ⟨k, hk, hkv⟩ := (Finset.mem_filter.mp hv).2.1
    exact ⟨k, hk, hkv.apply_iterate (T+1)⟩
  obtain ⟨gi, hi, hci, hsum⟩ := integer_core_with_endpoint_quota
    f connected T a m g h hc S hheads hquota
  have hex : ∃ v ∈ S, 1 ≤ hi v := by
    by_contra hn
    push_neg at hn
    have hz : ∀ v ∈ S, hi v = 0 := by intro v hv; have := hn v hv; omega
    have hs := Finset.sum_eq_zero hz
    omega
  obtain ⟨v, hv, hvi⟩ := hex
  exact ⟨gi, hi, hci, v, (Finset.mem_filter.mp hv).2.1, hvi⟩

theorem connected_real_to_numeric [Nonempty V]
    (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (T : ℕ) (a m : V → ℕ) (g h : V → ℝ)
    (hc : RealNumericCertificate f T a m g h) :
    ∃ gi hi : V → ℕ, NumericCertificate f T a m gi hi := by
  classical
  by_cases hd : Components.HasCycleDemand f a
  · obtain ⟨y, hy, hay⟩ := hd
    let C := EndpointDeletion.cycleVertices f y
    have hyC : y ∈ C := by
      simp [C, EndpointDeletion.cycleVertices, hy, connected]
    have hsumA : 0 < ∑ u ∈ C, a u :=
      hay.trans_le (Finset.single_le_sum (fun u _ => Nat.zero_le (a u)) hyC)
    have hquota := hc.2 y hy
    change (if 0 < ∑ u ∈ C, a u then (1 : ℝ) else 0) ≤ ∑ u ∈ C, h u at hquota
    rw [if_pos hsumA] at hquota
    obtain ⟨gi, hi, hci, v, hv, hvi⟩ :=
      connected_cycle_endpoint f connected T a m g h hc.1 y hquota
    exact ⟨gi, hi, hci, (Components.cycleQuota_iff_phase f connected a hi).mpr
      (fun _ => ⟨v, hv, hvi⟩)⟩
  · obtain ⟨gi, hi, hci⟩ := (unforced_real_iff_natural f connected T a m).mp ⟨g, h, hc.1⟩
    exact ⟨gi, hi, hci, (Components.cycleQuota_iff_phase f connected a hi).mpr
      (fun hdem => (hd hdem).elim)⟩

theorem real_to_numeric (f : V → V) (T : ℕ) (a m : V → ℕ) (g h : V → ℝ)
    (hc : RealNumericCertificate f T a m g h) :
    ∃ gi hi : V → ℕ, NumericCertificate f T a m gi hi := by
  apply (Components.exists_numericCertificate_iff_components f T a m).mpr
  intro c
  exact connected_real_to_numeric (Components.localNext f c)
    (Components.localNext_connected f c) T (Components.restrict f c a) (Components.restrict f c m)
    (Components.restrict f c g) (Components.restrict f c h)
    ((Components.realNumericCertificate_iff_components f T a m g h).mp hc c)

/-- The unrestricted aggregate real certificate is equivalent to a natural
certificate for every finite functional graph and every horizon. -/
theorem real_iff_numeric (f : V → V) (T : ℕ) (a m : V → ℕ) :
    (∃ g h : V → ℝ, RealNumericCertificate f T a m g h) ↔
      ∃ g h : V → ℕ, NumericCertificate f T a m g h := by
  constructor
  · rintro ⟨g, h, hc⟩
    exact real_to_numeric f T a m g h hc
  · rintro ⟨g, h, hc⟩
    exact ⟨fun v => (g v : ℝ), fun v => (h v : ℝ), numericCertificate_realCast f T a m g h hc⟩

/-- The real aggregate certificate yields a single circle with exact
inventory whenever the prescribed total inventory is positive. -/
theorem real_hasHost (f : V → V) (T : ℕ) (a m : V → ℕ) (hN : 0 < ∑ v, m v)
    (g h : V → ℝ) (hc : RealNumericCertificate f T a m g h) : HasHost f T a m := by
  obtain ⟨gi, hi, hci⟩ := real_to_numeric f T a m g h hc
  exact numericCertificate_hasHost f T a m gi hi hN hci

#print axioms integer_core_with_endpoint_quota
#print axioms connected_cycle_endpoint
#print axioms connected_real_to_numeric
#print axioms real_to_numeric
#print axioms real_iff_numeric
#print axioms real_hasHost
end OneRing.GeneralAggregate
