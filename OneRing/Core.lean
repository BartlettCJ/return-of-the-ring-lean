import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Data and finite trajectory operators for One Ring v1.32

The definitions use an arbitrary finite type in place of the paper's Fin n.
No connectedness, positivity of inventories, or endpoint condition is built
into the linear operators. Such assumptions must appear explicitly in results.
-/

namespace OneRing

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- The push-forward P = f_* in Section 3 of the paper. -/
def push [AddCommMonoid R] (f : V → V) (x : V → R) (y : V) : R :=
  ∑ v, if f v = y then x v else 0

/-- The (y,v) entry of K_T, counting j = 0,...,T including repeats. -/
def visits (f : V → V) (T : ℕ) (y v : V) : ℕ :=
  ∑ j ∈ Finset.range (T + 1), if (f^[j]) v = y then 1 else 0

/-- The finite-horizon occupation operator K_T. -/
def orbitSum [AddCommMonoid R] (f : V → V) (T : ℕ) (h : V → R) (y : V) : R :=
  ∑ j ∈ Finset.range (T + 1), push (f^[j]) h y

/-- The first three certificate families, with nonnegative variables explicit.
This definition intentionally contains neither endpoint quotas nor a host. -/
def CoreCertificate [AddCommMonoid R] [LE R] (f : V → V) (T : ℕ)
    (a m g h : V → R) : Prop :=
  (∀ v, 0 ≤ g v) ∧ (∀ v, 0 ≤ h v) ∧
  (∀ v, a v ≤ g v + h v) ∧
  (∀ v, push f g v ≤ g v + h v) ∧
  (∀ v, g v + orbitSum f T h v ≤ m v)

end OneRing
