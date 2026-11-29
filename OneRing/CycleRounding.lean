import OneRing.Operators
import OneRing.CyclePotential
import OneRing.CertificateCasts
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Rounding at fixed integral endpoint mass on a pure target cycle

The floor construction in this file is specific to bijective rules. A
finite-cycle potential existence theorem discharges the coboundary premise
in the final fixed-mass result. Incoming trees are not included.
-/

namespace OneRing.CycleRounding

open Function
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

section Additive
variable {R : Type*} [AddCommMonoid R]

/-- A permutation push-forward reads the unique predecessor. -/
theorem push_perm (f : Equiv.Perm V) (x : V → R) (v : V) :
    OneRing.push f x v = x (f.symm v) := by
  simp [OneRing.push, f.apply_eq_iff_eq_symm_apply]

/-- Every power of a permutation push-forward reads the iterated predecessor. -/
theorem push_perm_iterate (f : Equiv.Perm V) (n : ℕ) (x : V → R) (v : V) :
    OneRing.push ((f : V → V)^[n]) x v = x ((f.symm : V → V)^[n] v) := by
  induction n generalizing x v with
  | zero => exact congrFun (Operators.push_id x) v
  | succ n ih =>
    rw [Function.iterate_succ', ← Operators.push_comp, push_perm, ih]
    rfl

end Additive

/-- Cumulative potential differences telescope through every repeated turn. -/
theorem orbit_coboundary {R : Type*} [AddCommGroup R]
    (f : Equiv.Perm V) (T : ℕ) (s z : V → R) (v : V) :
    OneRing.orbitSum f T (fun u => s u - s (f.symm u) + z u) v =
      s v - s ((f.symm : V → V)^[T+1] v) +
        ∑ j ∈ Finset.range (T+1), z ((f.symm : V → V)^[j] v) := by
  unfold OneRing.orbitSum
  simp_rw [push_perm_iterate]
  rw [Finset.sum_add_distrib]
  have ht := Finset.sum_range_sub' (fun j => s ((f.symm : V → V)^[j] v)) (T+1)
  simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply'] using
    congrArg (fun q => q + ∑ j ∈ Finset.range (T+1),
      z ((f.symm : V → V)^[j] v)) ht

/-- Integer lower difference bounds are preserved when both potentials are floored. -/
theorem int_le_floor_difference (x y : ℝ) (z b : ℤ)
    (h : (b : ℝ) ≤ x - y + (z : ℝ)) : b ≤ ⌊x⌋ - ⌊y⌋ + z := by
  have hxy : y + ((b-z : ℤ) : ℝ) ≤ x := by push_cast; linarith
  have hf := Int.floor_mono hxy
  rw [Int.floor_add_intCast] at hf
  omega

/-- Integer upper difference bounds are preserved by the same common floor. -/
theorem floor_difference_le_int (x y : ℝ) (z b : ℤ)
    (h : x - y + (z : ℝ) ≤ (b : ℝ)) : ⌊x⌋ - ⌊y⌋ + z ≤ b := by
  have hxy : x ≤ y + ((b-z : ℤ) : ℝ) := by push_cast; linarith
  have hf := Int.floor_mono hxy
  rw [Int.floor_add_intCast] at hf
  omega

/-- Continuing counts from the common cumulative potential rounding. -/
noncomputable def roundedG (g s : V → ℝ) (v : V) : ℤ :=
  ⌊g v + s v⌋ - ⌊s v⌋

/-- Endpoint counts include the integral winding correction at the cycle cut. -/
noncomputable def roundedH (f : Equiv.Perm V) (s : V → ℝ) (z : V → ℤ) (v : V) : ℤ :=
  ⌊s v⌋ - ⌊s (f.symm v)⌋ + z v

/-- All three certificate families survive floor rounding when endpoint
counts have the stated integral coboundary. This intermediate result exposes
that premise explicitly; pure-cycle existence discharges it separately. -/
theorem round_core_of_coboundary (f : Equiv.Perm V) (T : ℕ) (a m : V → ℤ)
    (g h s : V → ℝ) (z : V → ℤ)
    (hcob : ∀ v, h v = s v - s (f.symm v) + (z v : ℝ))
    (hc : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h) :
    CoreCertificate f T a m (roundedG g s) (roundedH f s z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hg := int_le_floor_difference (g v + s v) (s v) 0 0 (by
      simpa only [Int.cast_zero, add_zero, add_sub_cancel_right] using hc.1 v)
    simpa only [roundedG, add_zero] using hg
  · intro v
    have hh := int_le_floor_difference (s v) (s (f.symm v)) (z v) 0 (by
      simpa only [Int.cast_zero, ← hcob v] using hc.2.1 v)
    exact hh
  · intro v
    have hd := hc.2.2.1 v
    rw [hcob v] at hd
    have hf := int_le_floor_difference (g v + s v) (s (f.symm v)) (z v) (a v) (by
      linarith)
    dsimp [roundedG, roundedH]
    omega
  · intro v
    have hm := hc.2.2.2.1 v
    rw [push_perm, hcob v] at hm
    have hf := floor_difference_le_int (g (f.symm v) + s (f.symm v))
      (g v + s v) 0 (z v) (by simp only [Int.cast_zero, add_zero]; linarith)
    rw [push_perm]
    dsimp [roundedG, roundedH]
    omega
  · intro v
    have hcap := hc.2.2.2.2 v
    have hh : h = fun u => s u - s (f.symm u) + (z u : ℝ) := funext hcob
    rw [hh, orbit_coboundary] at hcap
    let wz : ℤ := ∑ j ∈ Finset.range (T+1), z ((f.symm : V → V)^[j] v)
    have hwz : (wz : ℝ) = ∑ j ∈ Finset.range (T+1),
        (z ((f.symm : V → V)^[j] v) : ℝ) := by simp [wz]
    have hf := floor_difference_le_int (g v + s v)
      (s ((f.symm : V → V)^[T+1] v)) wz (m v) (by rw [hwz]; linarith)
    change roundedG g s v + orbitSum f T
      (fun u => (⌊s u⌋ : ℤ) - ⌊s (f.symm u)⌋ + z u) v ≤ m v
    rw [orbit_coboundary]
    dsimp [roundedG, wz] at *
    omega

omit [DecidableEq V] in
/-- Flooring does not change the integral total endpoint mass. -/
theorem roundedH_sum (f : Equiv.Perm V) (s : V → ℝ) (z : V → ℤ) :
    (∑ v, roundedH f s z v) = ∑ v, z v := by
  simp only [roundedH, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    f.symm.sum_comp (fun v => (⌊s v⌋ : ℤ)), sub_self, zero_add]

omit [DecidableEq V] in
/-- The real coboundary has the same mass as its integral winding correction. -/
theorem coboundary_sum (f : Equiv.Perm V) (h s : V → ℝ) (z : V → ℤ)
    (hcob : ∀ v, h v = s v - s (f.symm v) + (z v : ℝ)) :
    (∑ v, h v) = ((∑ v, z v : ℤ) : ℝ) := by
  simp only [hcob, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    f.symm.sum_comp s, sub_self, zero_add, Int.cast_sum]


/-- On an actual finite single cycle, every real core certificate with an
integer total endpoint mass rounds to an integer core certificate with
EXACTLY the same mass. The potential is constructed, not assumed. -/
theorem integer_core_at_integer_endpoint_mass [Nonempty V]
    (f : Equiv.Perm V) (transitive : ∀ u v, ∃ n, (f : V → V)^[n] u = v)
    (T : ℕ) (a m : V → ℤ) (g h : V → ℝ) (H : ℤ)
    (hc : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h)
    (hsum : (∑ v, h v) = (H : ℝ)) :
    ∃ gi hi : V → ℤ, CoreCertificate f T a m gi hi ∧ (∑ v, hi v) = H := by
  obtain ⟨s, z, hcob, hmass⟩ := integer_total_cumulative_potential f transitive h H hsum
  exact ⟨roundedG g s, roundedH f s z,
    round_core_of_coboundary f T a m g h s z hcob hc,
    (roundedH_sum f s z).trans hmass⟩

end OneRing.CycleRounding

#print axioms OneRing.CycleRounding.round_core_of_coboundary
#print axioms OneRing.CycleRounding.roundedH_sum

#print axioms OneRing.CycleRounding.integer_core_at_integer_endpoint_mass
