import OneRing.CycleRounding
import OneRing.CoreConvex
import OneRing.CirclePathInventory

/-!
# The aggregate-real implication for connected pure cycles

This is a clearly restricted result about the open aggregate implication in
v1.32. Every vertex must lie on the one target cycle: incoming trees are
excluded. No aggregate-to-phase implication is assumed. Fixed-integral-mass
floor rounding plus the already proved unforced integer theorem establishes
it. No historical or literature novelty is asserted.
-/

namespace OneRing

open scoped BigOperators
open Function

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The paper's aggregate cycle quota interpreted over real endpoint counts,
with eta still determined by the actual natural cycle demand. -/
def RealCycleQuota (f : V → V) (a : V → ℕ) (h : V → ℝ) : Prop :=
  ∀ y, y ∈ periodicPts f →
    (if 0 < ∑ v ∈ EndpointDeletion.cycleVertices f y, a v then (1 : ℝ) else 0) ≤
      ∑ v ∈ EndpointDeletion.cycleVertices f y, h v

/-- The full real relaxation from the paper's explicitly open implication. -/
def RealNumericCertificate (f : V → V) (T : ℕ) (a m : V → ℕ) (g h : V → ℝ) : Prop :=
  CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h ∧
    RealCycleQuota f a h

omit [DecidableEq V] in
/-- Real and natural quota definitions agree on natural endpoint vectors. -/
theorem realCycleQuota_natCast_iff (f : V → V) (a h : V → ℕ) :
    RealCycleQuota f a (fun v => (h v : ℝ)) ↔ EndpointDeletion.CycleQuota f a h := by
  unfold RealCycleQuota EndpointDeletion.CycleQuota
  constructor <;> intro hq y hy
  · have hs := hq y hy
    by_cases hp : 0 < ∑ v ∈ EndpointDeletion.cycleVertices f y, a v
    · rw [if_pos hp] at hs ⊢
      dsimp only at hs ⊢
      exact_mod_cast hs
    · rw [if_neg hp]
      exact Nat.zero_le _
  · have hs := hq y hy
    by_cases hp : 0 < ∑ v ∈ EndpointDeletion.cycleVertices f y, a v
    · rw [if_pos hp] at hs ⊢
      dsimp only at hs ⊢
      exact_mod_cast hs
    · rw [if_neg hp]
      exact Finset.sum_nonneg (fun v _ => Nat.cast_nonneg (h v))

/-- Integer certificates always give genuine aggregate real certificates. -/
theorem numericCertificate_realCast (f : V → V) (T : ℕ) (a m g h : V → ℕ)
    (hc : NumericCertificate f T a m g h) :
    RealNumericCertificate f T a m (fun v => (g v : ℝ)) (fun v => (h v : ℝ)) :=
  ⟨(coreCertificate_nat_real f T a m g h).mpr hc.1,
    (realCycleQuota_natCast_iff f a h).mpr hc.2⟩

namespace CycleRounding

variable [Nonempty V]

/-- A real certificate on one directed cycle with total endpoints at least
one yields a natural certificate whose total endpoints is at least one.
The proof constructs the needed integer-mass slice; it does not assume
an integral optimum for the endpoint-sum objective. -/
theorem integer_core_with_positive_endpoint_mass
    (f : Equiv.Perm V) (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v)
    (T : ℕ) (a m : V → ℕ) (g h : V → ℝ)
    (hc : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h)
    (hpositive : (1 : ℝ) ≤ ∑ v, h v) :
    ∃ gi hi : V → ℕ, CoreCertificate f T a m gi hi ∧ 1 ≤ ∑ v, hi v := by
  obtain ⟨g₀, h₀, hc₀⟩ := (unforced_real_iff_natural f
    (transitive_permutation_connected f transitive) T a m).mp ⟨g, h, hc⟩
  by_cases hmass : 1 ≤ ∑ v, h₀ v
  · exact ⟨g₀, h₀, hc₀, hmass⟩
  have hzero : (∑ v, h₀ v) = 0 := by omega
  have hzeroR : (∑ v, (h₀ v : ℝ)) = 0 := by exact_mod_cast hzero
  let H : ℝ := ∑ v, h v
  have hH : 0 < H := by dsimp [H]; linarith
  let c : ℝ := 1 / H
  have hc_nonneg : 0 ≤ c := div_nonneg (by norm_num) hH.le
  have hc_le : c ≤ 1 := by
    apply (div_le_iff₀ hH).mpr
    dsimp [H]
    linarith
  let gm : V → ℝ := fun v => (1-c) * (g₀ v : ℝ) + c*g v
  let hm : V → ℝ := fun v => (1-c) * (h₀ v : ℝ) + c*h v
  have hcmean : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) gm hm :=
    coreCertificate_convex_combination f T _ _ _ _ _ _ c hc_nonneg hc_le
      ((coreCertificate_nat_real f T a m g₀ h₀).mpr hc₀) hc
  have hmean : (∑ v, hm v) = 1 := by
    simp only [hm, Finset.sum_add_distrib, ← Finset.mul_sum, hzeroR, mul_zero, zero_add]
    change (1 / H) * H = 1
    exact div_mul_cancel₀ 1 (ne_of_gt hH)
  have hcmean' : CoreCertificate f T (fun v => ((a v : ℤ) : ℝ))
      (fun v => ((m v : ℤ) : ℝ)) gm hm := by simpa using hcmean
  obtain ⟨gi, hi, hci, hisum⟩ := integer_core_at_integer_endpoint_mass f transitive T
    (fun v => (a v : ℤ)) (fun v => (m v : ℤ)) gm hm 1 hcmean' (by simpa using hmean)
  refine ⟨fun v => (gi v).toNat, fun v => (hi v).toNat,
    coreCertificate_toNat f T a m gi hi hci, ?_⟩
  have hcast : ∀ v, ((hi v).toNat : ℤ) = hi v := fun v => Int.toNat_of_nonneg (hci.2.1 v)
  have hs : ((∑ v, (hi v).toNat : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_sum]
    simp_rw [hcast]
    exact hisum
  have hsN : (∑ v, (hi v).toNat) = 1 := by exact_mod_cast hs
  change 1 ≤ ∑ v, (hi v).toNat
  omega

/-- Exact aggregate-real-to-integer implication for one nonempty pure cycle.
The final statement has the original four certificate families. -/
theorem pure_cycle_real_iff_numeric
    (f : Equiv.Perm V) (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v)
    (T : ℕ) (a m : V → ℕ) :
    (∃ g h : V → ℝ, RealNumericCertificate f T a m g h) ↔
      ∃ g h : V → ℕ, NumericCertificate f T a m g h := by
  constructor
  · rintro ⟨g, h, hc, hq⟩
    by_cases hd : 0 < ∑ v, a v
    · let root : V := Classical.arbitrary V
      have hmass := hq root (permutation_all_periodic f root)
      rw [transitive_cycleVertices_eq_univ f transitive root, if_pos hd] at hmass
      obtain ⟨gi, hi, hci, hHi⟩ :=
        integer_core_with_positive_endpoint_mass f transitive T a m g h hc hmass
      refine ⟨gi, hi, hci, ?_⟩
      intro y hy
      rw [transitive_cycleVertices_eq_univ f transitive y, if_pos hd]
      exact hHi
    · obtain ⟨gi, hi, hci⟩ := (unforced_real_iff_natural f
        (transitive_permutation_connected f transitive) T a m).mp ⟨g, h, hc⟩
      refine ⟨gi, hi, hci, ?_⟩
      intro y hy
      rw [transitive_cycleVertices_eq_univ f transitive y, if_neg hd]
      exact Nat.zero_le _
  · rintro ⟨g, h, hc⟩
    exact ⟨fun v => (g v : ℝ), fun v => (h v : ℝ), numericCertificate_realCast f T a m g h hc⟩

/-- Same restricted theorem in the paper's actual functional-map language:
weakly connected, and every vertex belongs to its target cycle. No
permutation representation is assumed in this wrapper. -/
theorem connected_pure_cycle_real_iff_numeric
    (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (periodic : ∀ v, v ∈ periodicPts f) (T : ℕ) (a m : V → ℕ) :
    (∃ g h : V → ℝ, RealNumericCertificate f T a m g h) ↔
      ∃ g h : V → ℕ, NumericCertificate f T a m g h := by
  obtain ⟨p, hp, ht⟩ := connected_periodic_exists_transitive_perm f connected periodic
  simpa only [hp] using pure_cycle_real_iff_numeric p ht T a m

/-- A positive-inventory aggregate real witness on a pure cycle constructs
an actual one-circle host, through the full proved numerical construction. -/
theorem pure_cycle_real_hasHost
    (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (periodic : ∀ v, v ∈ periodicPts f) (T : ℕ) (a m : V → ℕ)
    (hN : 0 < ∑ v, m v) (g h : V → ℝ)
    (hc : RealNumericCertificate f T a m g h) : HasHost f T a m := by
  obtain ⟨gi, hi, hci⟩ := (connected_pure_cycle_real_iff_numeric f connected periodic T a m).mp
    ⟨g, h, hc⟩
  exact numericCertificate_hasHost f T a m gi hi hN hci

end CycleRounding
end OneRing

#print axioms OneRing.CycleRounding.integer_core_with_positive_endpoint_mass
#print axioms OneRing.CycleRounding.pure_cycle_real_iff_numeric
#print axioms OneRing.CycleRounding.connected_pure_cycle_real_iff_numeric
#print axioms OneRing.CycleRounding.pure_cycle_real_hasHost
