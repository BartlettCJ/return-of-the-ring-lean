import OneRing.Core
import Mathlib.Tactic

/-! Exact convex combinations of the three linear certificate families. -/

namespace OneRing

open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem push_linear_combination (f : V → V) (r s : ℝ) (u v : V → ℝ) (y : V) :
    push f (fun x => r * u x + s * v x) y = r * push f u y + s * push f v y := by
  unfold push
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

theorem orbitSum_linear_combination (f : V → V) (T : ℕ)
    (r s : ℝ) (u v : V → ℝ) (y : V) :
    orbitSum f T (fun x => r * u x + s * v x) y =
      r * orbitSum f T u y + s * orbitSum f T v y := by
  unfold orbitSum
  simp_rw [push_linear_combination]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The exact common-data certificate polyhedron is convex. -/
theorem coreCertificate_convex_combination (f : V → V) (T : ℕ) (a m : V → ℝ)
    (g₀ h₀ g₁ h₁ : V → ℝ) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (h0 : CoreCertificate f T a m g₀ h₀)
    (h1 : CoreCertificate f T a m g₁ h₁) :
    CoreCertificate f T a m
      (fun v => (1-c)*g₀ v + c*g₁ v) (fun v => (1-c)*h₀ v + c*h₁ v) := by
  have hcomp : 0 ≤ 1-c := sub_nonneg.mpr hc₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact add_nonneg (mul_nonneg hcomp (h0.1 v)) (mul_nonneg hc₀ (h1.1 v))
  · intro v
    exact add_nonneg (mul_nonneg hcomp (h0.2.1 v)) (mul_nonneg hc₀ (h1.2.1 v))
  · intro v
    have hb0 := mul_le_mul_of_nonneg_left (h0.2.2.1 v) hcomp
    have hb1 := mul_le_mul_of_nonneg_left (h1.2.2.1 v) hc₀
    dsimp only
    nlinarith
  · intro v
    rw [push_linear_combination]
    have hb0 := mul_le_mul_of_nonneg_left (h0.2.2.2.1 v) hcomp
    have hb1 := mul_le_mul_of_nonneg_left (h1.2.2.2.1 v) hc₀
    dsimp only
    nlinarith
  · intro v
    rw [orbitSum_linear_combination]
    have hb0 := mul_le_mul_of_nonneg_left (h0.2.2.2.2 v) hcomp
    have hb1 := mul_le_mul_of_nonneg_left (h1.2.2.2.2 v) hc₀
    dsimp only
    nlinarith

end OneRing

#print axioms OneRing.coreCertificate_convex_combination
