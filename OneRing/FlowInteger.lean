import OneRing.FlowTU
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Integer solutions of unimodular tight systems

The Cramer/adjugate part of v1.32 Lemma `lem:flow`. No integer solution
is assumed: it is explicitly produced from the integer adjugate and right-hand side.
-/
namespace OneRing.Flow
open Matrix

lemma totallyUnimodular_det_sq {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℤ) (hA : A.IsTotallyUnimodular) (hn : A.det ≠ 0) :
    A.det * A.det = 1 := by
  have hs : A.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    simpa using ((Matrix.isTotallyUnimodular_iff_fintype A).mp hA) J id id
  obtain ⟨s, hs⟩ := hs
  cases s with
  | zero => simp at hs; exact (hn hs.symm).elim
  | neg => have hd : A.det = -1 := by simpa using hs.symm
           rw [hd]; norm_num
  | pos => have hd : A.det = 1 := by simpa using hs.symm
           rw [hd]; norm_num

/-- A real solution of a nonsingular integer TU square system is integer.
The output integer vector is constructed using the adjugate. -/
theorem integer_of_unimodular_system {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℤ) (b : J → ℤ) (x : J → ℝ)
    (hA : A.IsTotallyUnimodular) (hn : A.det ≠ 0)
    (heq : A.map (fun z : ℤ => (z : ℝ)) *ᵥ x = fun j => (b j : ℝ)) :
    ∃ z : J → ℤ, ∀ j, (z j : ℝ) = x j := by
  let C : Matrix J J ℝ := A.map (fun z : ℤ => (z : ℝ))
  let z : J → ℤ := fun j => A.det * (A.adjugate *ᵥ b) j
  refine ⟨z, ?_⟩
  have hs : A.det * A.det = 1 := totallyUnimodular_det_sq A hA hn
  have hsR : (A.det : ℝ) * (A.det : ℝ) = 1 := by exact_mod_cast hs
  have hAdj : A.adjugate.map (fun z : ℤ => (z : ℝ)) = C.adjugate := by
    exact (Int.castRingHom ℝ).map_adjugate A
  have hd : C.det = (A.det : ℝ) := (Int.cast_det A).symm
  have hmul : C.adjugate *ᵥ (fun j => (b j : ℝ)) = C.det • x := by
    change C.adjugate *ᵥ (fun j => (b j : ℝ)) = C.det • x
    rw [← heq, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  intro j
  have hcomponent : ((A.adjugate *ᵥ b) j : ℝ) = (A.det : ℝ) * x j := by
    calc
      ((A.adjugate *ᵥ b) j : ℝ) =
          (A.adjugate.map (fun z : ℤ => (z : ℝ)) *ᵥ (fun k => (b k : ℝ))) j :=
        (Int.castRingHom ℝ).map_mulVec A.adjugate b j
      _ = (A.det : ℝ) * x j := by
        rw [hAdj]
        simpa [hd] using congrFun hmul j
  change ((A.det * (A.adjugate *ᵥ b) j : ℤ) : ℝ) = x j
  rw [Int.cast_mul, hcomponent, ← mul_assoc, hsR, one_mul]

/-- A tight, nonsingular subsystem of an integer TU inequality matrix
forces every coordinate of the real point to be an integer. -/
theorem integer_of_tight_subsystem {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (b : I → ℤ) (x : J → ℝ)
    (hA : A.IsTotallyUnimodular) (rows : J → I)
    (hn : (A.submatrix rows id).det ≠ 0)
    (htight : ∀ j, ∑ k, (A (rows j) k : ℝ) * x k = (b (rows j) : ℝ)) :
    ∃ z : J → ℤ, ∀ j, (z j : ℝ) = x j := by
  apply integer_of_unimodular_system (A.submatrix rows id) (b ∘ rows) x
      (hA.submatrix rows id) hn
  ext j
  exact htight j

#print axioms integer_of_unimodular_system
#print axioms integer_of_tight_subsystem

end OneRing.Flow
