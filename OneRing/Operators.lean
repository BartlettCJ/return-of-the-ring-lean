import OneRing.Core
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Correspondence with the paper's literal P and K_T matrices

The development's `push (f^[j])` representation is identified here with
iterating push-forward and with multiplication by the actual matrix power
`P^j`. `orbitSum` is therefore exactly `(I + P + ... + P^T) h`, including
repeated cycle traversals. These are universal identities, not conventions.
-/

namespace OneRing.Operators

open scoped BigOperators
open Function Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V]

section Additive
variable [AddCommMonoid R]

/-- The identity map acts as the identity push-forward. -/
theorem push_id (x : V → R) : OneRing.push id x = x := by
  funext y
  simp [OneRing.push]

/-- Composition of deterministic maps is composition of their push-forwards. -/
theorem push_comp (f g : V → V) (x : V → R) :
    OneRing.push g (OneRing.push f x) = OneRing.push (g ∘ f) x := by
  funext y
  unfold OneRing.push
  calc
    _ = ∑ v, ∑ u, if f u = v ∧ g v = y then x u else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hg : g v = y <;> simp [hg]
    _ = ∑ u, ∑ v, if f u = v ∧ g v = y then x u else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_eq_single (f u)]
      · simp [Function.comp_apply]
      · intro v hv hne
        simp [Ne.symm hne]
      · simp

/-- The jth iterate push-forward is precisely the jth power of the operator P. -/
theorem push_iterate (f : V → V) (n : ℕ) (x : V → R) :
    OneRing.push (f^[n]) x = (OneRing.push f)^[n] x := by
  induction n generalizing x with
  | zero => exact push_id x
  | succ n ih =>
    rw [Function.iterate_succ, ← push_comp, ih]
    rfl

end Additive

section Matrix
variable [Semiring R]

/-- The literal matrix P=f_* from the paper, with row y and column v. -/
def transition (f : V → V) : Matrix V V R := fun y v => if f v = y then 1 else 0

/-- Matrix multiplication by P has exactly the paper's fibre-sum formula. -/
theorem transition_mulVec (f : V → V) (x : V → R) :
    (transition f).mulVec x = OneRing.push f x := by
  funext y
  simp only [Matrix.mulVec, dotProduct, transition, OneRing.push]
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs <;> simp

/-- Composition identity for the literal transition matrices. -/
theorem transition_mul (f g : V → V) :
    (transition g : Matrix V V R) * transition f = transition (g ∘ f) := by
  ext y v
  simp only [Matrix.mul_apply, transition, Function.comp_apply]
  rw [Finset.sum_eq_single (f v)]
  · simp
  · intro u hu hne
    simp [Ne.symm hne]
  · simp

/-- The actual jth power matrix has an entry 1 exactly at f^j(v). -/
theorem transition_pow (f : V → V) (n : ℕ) :
    (transition f : Matrix V V R) ^ n = transition (f^[n]) := by
  induction n with
  | zero =>
    ext y v
    simp [transition, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ, ih, transition_mul]
    rfl

/-- K_T is defined literally as the sum of powers P^j from j=0 through T. -/
def occupation (f : V → V) (T : ℕ) : Matrix V V R :=
  ∑ j ∈ Finset.range (T+1), (transition f) ^ j

/-- Repeated visits are exactly the natural coefficients of the literal K_T. -/
theorem occupation_apply (f : V → V) (T : ℕ) (y v : V) :
    (occupation f T : Matrix V V R) y v = (OneRing.visits f T y v : R) := by
  simp only [occupation, Matrix.sum_apply, transition_pow, transition,
    OneRing.visits, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp

/-- Complete correspondence of the formal occupation action to the paper's K_T. -/
theorem occupation_mulVec (f : V → V) (T : ℕ) (h : V → R) :
    (occupation f T).mulVec h = OneRing.orbitSum f T h := by
  funext y
  simp only [occupation, Matrix.mulVec, dotProduct, Matrix.sum_apply, OneRing.orbitSum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [transition_pow]
  exact congrFun (transition_mulVec (f^[j]) h) y

end Matrix
end OneRing.Operators

#print axioms OneRing.Operators.push_iterate
#print axioms OneRing.Operators.transition_pow
#print axioms OneRing.Operators.occupation_apply
#print axioms OneRing.Operators.occupation_mulVec
