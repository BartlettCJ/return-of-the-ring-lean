import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Embedding.Basic
import Lean.Elab.Tactic.Omega

/-!
# Protected orbit blocks inside the actual modulo-indexed circular word

This file uses the paper's literal circular indexing.  An orbit block with
`r` selected prefix positions and `T` appended suffix positions gives `r`
distinct `T`-good positions in any surrounding word.  The surrounding lists
may be other completed blocks or unused inventory inserted at joins.
-/

namespace OneRing.Circle

variable {V : Type*}

/-- Literal circular reading of a nonempty finite word. -/
def circularRead (w : List V) (nonempty : 0 < w.length) (i : ℕ) : V :=
  w[i % w.length]'(Nat.mod_lt i nonempty)

/-- The paper's goodness condition, including repeated wrapping. -/
def Good (f : V → V) (T : ℕ) (w : List V) (nonempty : 0 < w.length)
    (i : ℕ) : Prop :=
  ∀ t, t ≤ T → circularRead w nonempty (i + t) =
    f^[t] (circularRead w nonempty i)

theorem circularRead_of_lt (w : List V) (nonempty : 0 < w.length)
    (i : ℕ) (hi : i < w.length) : circularRead w nonempty i = w[i] := by
  simp [circularRead, Nat.mod_eq_of_lt hi]

theorem circularRead_periodic (w : List V) (nonempty : 0 < w.length) (i : ℕ) :
    circularRead w nonempty (i + w.length) = circularRead w nonempty i := by
  simp [circularRead]

/-- An orbit word uses every iterate, including repetitions on target cycles. -/
def orbitWord (f : V → V) (start : V) (length : ℕ) : List V :=
  List.ofFn (fun i : Fin length => f^[i.val] start)

@[simp] theorem length_orbitWord (f : V → V) (start : V) (n : ℕ) :
    (orbitWord f start n).length = n := by simp [orbitWord]

/-- A block's physical index retains its ordinary, unwrapped value in the
larger circle.  No assumptions on the surrounding labels are needed. -/
theorem circularRead_embedded
    (before block after : List V) (i : ℕ) (hi : i < block.length)
    (nonempty : 0 < (before ++ block ++ after).length) :
    circularRead (before ++ block ++ after) nonempty (before.length + i) = block[i] := by
  have hbound : before.length + i < (before ++ block ++ after).length := by
    simp only [List.length_append]
    omega
  rw [circularRead_of_lt _ _ _ hbound]
  rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
  rw [List.getElem_append_right (by omega)]
  simp

/-- Every selected prefix position has the complete promised orbit window,
even after arbitrary other blocks or unused labels are placed at joins. -/
theorem protected_block_good (f : V → V) (start : V) (r T : ℕ)
    (before after : List V) (i : ℕ) (hi : i < r)
    (nonempty : 0 < (before ++ orbitWord f start (r + T) ++ after).length) :
    Good f T (before ++ orbitWord f start (r + T) ++ after) nonempty
      (before.length + i) := by
  intro t ht
  have hi_block : i < (orbitWord f start (r + T)).length := by simp; omega
  have hit_block : i + t < (orbitWord f start (r + T)).length := by simp; omega
  rw [Nat.add_assoc,
    circularRead_embedded before (orbitWord f start (r + T)) after (i + t) hit_block,
    circularRead_embedded before (orbitWord f start (r + T)) after i hi_block]
  simp only [orbitWord, List.getElem_ofFn]
  rw [Nat.add_comm i t, Function.iterate_add_apply]

/-- The `r` starts supplied by a block are distinct physical positions. -/
def blockStartEmbedding (f : V → V) (start : V) (r T : ℕ)
    (before after : List V) :
    Fin r ↪ Fin (before ++ orbitWord f start (r + T) ++ after).length where
  toFun i := ⟨before.length + i.val, by
    simp only [List.length_append, length_orbitWord]
    have := i.isLt
    omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only at this
    omega

/-- A fully explicit block construction, with the literal label and goodness
of every selected position.  It supplies no hypothesis asserting these facts. -/
theorem protected_block_starts (f : V → V) (start : V) (r T : ℕ)
    (before after : List V)
    (nonempty : 0 < (before ++ orbitWord f start (r + T) ++ after).length) :
    ∃ starts : Fin r ↪ Fin (before ++ orbitWord f start (r + T) ++ after).length,
      ∀ i, circularRead (before ++ orbitWord f start (r + T) ++ after)
          nonempty (starts i).val = f^[i.val] start ∧
        Good f T (before ++ orbitWord f start (r + T) ++ after)
          nonempty (starts i).val := by
  refine ⟨blockStartEmbedding f start r T before after, ?_⟩
  intro i
  constructor
  · change circularRead _ _ (before.length + i.val) = _
    rw [circularRead_embedded before (orbitWord f start (r + T)) after i.val
      (by simp; have := i.isLt; omega)]
    simp [orbitWord]
  · exact protected_block_good f start r T before after i.val i.isLt nonempty

end OneRing.Circle

#print axioms OneRing.Circle.protected_block_good
#print axioms OneRing.Circle.protected_block_starts
