import Std
import Lean.Elab.Tactic.Omega

/-!
# Integer reconstruction after a unicyclic network optimization

This file checks the exact algebraic reconstruction step.  It does not assert
the graph-kernel theorem or the existence of an integral network optimum.
Those are explicit hypotheses supplied by the written proof.

All coordinates are mathematical integers, not machine integers.  `image`
stands for the already evaluated vector `A*x`.  The theorem assumes the
network discrepancy has the form `lambda * z`, where `z` is the 0/1 cycle
indicator, and assumes the selected cycle-row cost is at most its budget.
-/

namespace SiHCapacity

theorem integer_reconstruction
    {E : Type} (image slack budget z : E → Int) (lambda : Int) (chosen : E)
    (slack_nonnegative : ∀ e, 0 ≤ slack e)
    (cycle_indicator : ∀ e, z e = 0 ∨ z e = 1)
    (chosen_on_cycle : z chosen = 1)
    (discrepancy : ∀ e, image e + slack e - budget e = lambda * z e)
    (cost_bound : image chosen + slack chosen ≤ budget chosen) :
    lambda ≤ 0 ∧
      (∀ e, image e ≤ budget e) ∧
      (∀ e, 0 ≤ slack e - lambda * z e) ∧
      (∀ e, image e + (slack e - lambda * z e) = budget e) := by
  have chosen_discrepancy := discrepancy chosen
  rw [chosen_on_cycle, Int.mul_one] at chosen_discrepancy
  have lambda_nonpositive : lambda ≤ 0 := by omega
  have row_result : ∀ e,
      image e ≤ budget e ∧
      0 ≤ slack e - lambda * z e ∧
      image e + (slack e - lambda * z e) = budget e := by
    intro e
    have hs := slack_nonnegative e
    have hd := discrepancy e
    rcases cycle_indicator e with hz | hz
    · rw [hz, Int.mul_zero] at hd ⊢
      omega
    · rw [hz, Int.mul_one] at hd ⊢
      omega
  exact ⟨lambda_nonpositive, (fun e => (row_result e).1),
    (fun e => (row_result e).2.1), (fun e => (row_result e).2.2)⟩

/- The rowwise box minimum bound proves the repaired slack still respects
   the finite upper bounds used by the min-cost-flow reduction. -/
theorem repaired_slack_upper_bound
    {E : Type} (image budget rowMinimum : E → Int)
    (image_above_minimum : ∀ e, rowMinimum e ≤ image e) :
    ∀ e, budget e - image e ≤ budget e - rowMinimum e := by
  intro e
  have hm := image_above_minimum e
  omega

/- The application uses nonnegative capacity use, giving the simpler bound
   0 <= canonical slack <= capacity budget. -/
theorem capacity_slack_bounds
    {E : Type} (image budget : E → Int)
    (image_nonnegative : ∀ e, 0 ≤ image e)
    (image_feasible : ∀ e, image e ≤ budget e) :
    ∀ e, 0 ≤ budget e - image e ∧ budget e - image e ≤ budget e := by
  intro e
  have hn := image_nonnegative e
  have hf := image_feasible e
  omega

end SiHCapacity

#print axioms SiHCapacity.integer_reconstruction
#print axioms SiHCapacity.repaired_slack_upper_bound
#print axioms SiHCapacity.capacity_slack_bounds
