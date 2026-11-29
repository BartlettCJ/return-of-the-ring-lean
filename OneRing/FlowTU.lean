import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Tactic

/-!
# Incidence matrices are totally unimodular

This development proves the determinant induction in v1.32, Lemma `lem:flow`.
It treats loops and parallel arcs, and permits arbitrary injective deletion of rows.
It does not assume total unimodularity as a certificate hypothesis.
-/

namespace OneRing.Flow

open Matrix Finset

/-- The elementary column property of an oriented incidence matrix. -/
structure IncidenceLike {I J : Type*} (A : Matrix I J ℤ) : Prop where
  entries : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1
  unique_pos : ∀ j i k, A i j = 1 → A k j = 1 → i = k
  unique_neg : ∀ j i k, A i j = -1 → A k j = -1 → i = k

lemma IncidenceLike.submatrix {I J I' J' : Type*} {A : Matrix I J ℤ}
    (h : IncidenceLike A) (f : I' → I) (g : J' → J) (hf : Function.Injective f) :
    IncidenceLike (A.submatrix f g) where
  entries i j := h.entries (f i) (g j)
  unique_pos j i k hi hk := hf (h.unique_pos (g j) (f i) (f k) hi hk)
  unique_neg j i k hi hk := hf (h.unique_neg (g j) (f i) (f k) hi hk)

lemma sign_member (a : ℤ) (h : a = 0 ∨ a = 1 ∨ a = -1) :
    a ∈ Set.range (SignType.cast : SignType → ℤ) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

lemma column_sum_zero {I J : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I J ℤ} (h : IncidenceLike A) (j : J)
    (hp : ∃ i, A i j = 1) (hn : ∃ i, A i j = -1) :
    ∑ i, A i j = 0 := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨n, hn⟩ := hn
  have hpn : p ≠ n := by intro e; subst n; omega
  have hform : ∀ i, A i j = (if i = p then 1 else 0) - (if i = n then 1 else 0) := by
    intro i
    by_cases hip : i = p
    · subst i; simp [hp, hpn]
    by_cases hin : i = n
    · subst i; simp [hn, Ne.symm hpn]
    simp only [if_neg hip, if_neg hin, sub_zero]
    rcases h.entries i j with hz | hpos | hneg
    · exact hz
    · exact False.elim (hip (h.unique_pos j i p hpos hp))
    · exact False.elim (hin (h.unique_neg j i n hneg hn))
  simp_rw [hform]
  simp [Finset.sum_sub_distrib]

/-- All square incidence-like matrices have determinant `0`, `1`, or `-1`. -/
theorem incidenceLike_det_sign (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IncidenceLike A) : A.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    by_cases hsparse : ∃ j i, ∀ k, k ≠ i → A k j = 0
    · obtain ⟨j, i, hi⟩ := hsparse
      have hexpand := Matrix.det_succ_column A j
      have hsum : (∑ k : Fin (n+1), (-1) ^ (k + j : ℕ) * A k j *
          (A.submatrix k.succAbove j.succAbove).det) =
          (-1) ^ (i + j : ℕ) * A i j * (A.submatrix i.succAbove j.succAbove).det := by
        apply Fintype.sum_eq_single i
        intro k hk
        simp [hi k hk]
      rw [hexpand, hsum]
      change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
      refine mul_mem (mul_mem ?_ (sign_member _ (hA.entries i j))) ?_
      · apply pow_mem
        exact ⟨-1, by simp⟩
      · exact ih _ (hA.submatrix _ _ Fin.succAbove_right_injective)
    · push_neg at hsparse
      have hboth : ∀ j, (∃ i, A i j = 1) ∧ (∃ i, A i j = -1) := by
        intro j
        obtain ⟨i, _, hi⟩ := hsparse j (0 : Fin (n+1))
        obtain ⟨k, hki, hk⟩ := hsparse j i
        rcases hA.entries i j with hi0 | hi1 | hin
        · exact False.elim (hi hi0)
        · refine ⟨⟨i, hi1⟩, ?_⟩
          rcases hA.entries k j with hk0 | hk1 | hkn
          · exact False.elim (hk hk0)
          · exact False.elim (hki (hA.unique_pos j k i hk1 hi1))
          · exact ⟨k, hkn⟩
        · refine ⟨?_, ⟨i, hin⟩⟩
          rcases hA.entries k j with hk0 | hk1 | hkn
          · exact False.elim (hk hk0)
          · exact ⟨k, hk1⟩
          · exact False.elim (hki (hA.unique_neg j k i hkn hin))
      have hsums : ∀ j, ∑ i, A i j = 0 := fun j =>
        column_sum_zero hA j (hboth j).1 (hboth j).2
      have hdet : A.det = 0 := by
        by_contra hd
        have hlin := Matrix.linearIndependent_rows_of_det_ne_zero hd
        have hrows : ∑ i : Fin (n+1), (1 : ℤ) • A.row i = 0 := by
          ext j
          simpa [Matrix.row, Finset.sum_apply] using hsums j
        have hz := Fintype.linearIndependent_iff.mp hlin (fun _ => 1) hrows 0
        norm_num at hz
      exact ⟨0, by simpa using hdet.symm⟩

/-- Total unimodularity follows from the actual incidence column property. -/
theorem incidenceLike_totallyUnimodular {I J : Type*} {A : Matrix I J ℤ}
    (hA : IncidenceLike A) : A.IsTotallyUnimodular := by
  intro k f g hf _
  exact incidenceLike_det_sign k _ (hA.submatrix f g hf)

/-- Incidence convention of the paper: `+1` at the head, `-1` at the tail. -/
def incidence {V E : Type*} [DecidableEq V] (tail head : E → V) : Matrix V E ℤ :=
  fun v e => (if head e = v then 1 else 0) - (if tail e = v then 1 else 0)

lemma incidence_like {V E : Type*} [DecidableEq V] (tail head : E → V) :
    IncidenceLike (incidence tail head) where
  entries v e := by
    simp only [incidence]
    split_ifs <;> norm_num
  unique_pos e v w hv hw := by
    have hv' : head e = v := by
      by_contra h
      simp only [incidence, if_neg h] at hv
      split_ifs at hv <;> omega
    have hw' : head e = w := by
      by_contra h
      simp only [incidence, if_neg h] at hw
      split_ifs at hw <;> omega
    exact hv'.symm.trans hw'
  unique_neg e v w hv hw := by
    have hv' : tail e = v := by
      by_contra h
      simp only [incidence, if_neg h, sub_zero] at hv
      split_ifs at hv
    have hw' : tail e = w := by
      by_contra h
      simp only [incidence, if_neg h, sub_zero] at hw
      split_ifs at hw
    exact hv'.symm.trans hw'

/-- Directed incidence matrices are TU, allowing loops and parallel columns. -/
theorem incidence_totallyUnimodular {V E : Type*} [DecidableEq V] (tail head : E → V) :
    (incidence tail head).IsTotallyUnimodular :=
  incidenceLike_totallyUnimodular (incidence_like tail head)

/-- The same theorem for any reduced incidence matrix (and any row restriction). -/
theorem reducedIncidence_totallyUnimodular {V E W : Type*} [DecidableEq V]
    (tail head : E → V) (rows : W → V) :
    ((incidence tail head).submatrix rows id).IsTotallyUnimodular :=
  (incidence_totallyUnimodular tail head).submatrix rows id

#print axioms incidence_totallyUnimodular
#print axioms reducedIncidence_totallyUnimodular

end OneRing.Flow
