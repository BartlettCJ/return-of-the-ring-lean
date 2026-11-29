import OneRing.CircleAssembly
import OneRing.CircleMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Literal one-circle assembly with exact inventories

Finite orbit blocks are laid out consecutively using `finSigmaFinEquiv`.
Unused copies are appended after all protected suffixes. An explicit embedding
of all selected prefix positions proves their physical distinctness.
-/

open scoped BigOperators
open Function

namespace OneRing.Circle.Inventory

variable {V : Type*}

section Counts
variable [DecidableEq V]

lemma count_eq_sum (w : List V) (v : V) :
    w.count v = (w.map (fun x => if x = v then 1 else 0)).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, ih, beq_iff_eq]
    omega

lemma count_ofFn {n : ℕ} (label : Fin n → V) (v : V) :
    (List.ofFn label).count v = ∑ i, if label i = v then 1 else 0 := by
  rw [count_eq_sum]
  simp [List.map_ofFn, List.sum_ofFn]

lemma sum_counts [Fintype V] (w : List V) : (∑ v, w.count v) = w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih, beq_iff_eq]
    simp


/-- An explicit list containing exactly the requested number of copies of each
    label. Zero counts and an empty resulting list are permitted. -/
noncomputable def inventoryWord [Fintype V] (m : V → ℕ) : List V :=
  List.ofFn (fun i : Fin (Fintype.card (Slots m)) =>
    ((Fintype.equivFin (Slots m)).symm i).1)

theorem inventoryWord_count [Fintype V] (m : V → ℕ) (v : V) :
    (inventoryWord m).count v = m v := by
  classical
  unfold inventoryWord
  rw [count_ofFn]
  rw [(Fintype.equivFin (Slots m)).symm.sum_comp
    (fun s => if s.1 = v then (1 : ℕ) else 0)]
  have hc := card_slots_label m v
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter] at hc
  exact hc

end Counts

/-- Total completed block length. -/
def blockLength {k : ℕ} (r : Fin k → ℕ) (T : ℕ) : ℕ := ∑ i, (r i + T)

/-- The consecutive physical position of one slot in a completed block. -/
def blockPosition {k : ℕ} (r : Fin k → ℕ) (T : ℕ)
    (i : Fin k) (j : Fin (r i + T)) : Fin (blockLength r T) :=
  finSigmaFinEquiv ⟨i, j⟩

/-- A literal finite word formed by consecutive orbit blocks. -/
def blocksWord {k : ℕ} (f : V → V) (T : ℕ) (r : Fin k → ℕ)
    (start : Fin k → V) : List V :=
  List.ofFn (fun q : Fin (blockLength r T) =>
    let p : Σ i : Fin k, Fin (r i + T) := finSigmaFinEquiv.symm q
    f^[p.2.val] (start p.1))

@[simp] lemma blocksWord_length {k : ℕ} (f : V → V) (T : ℕ) (r : Fin k → ℕ)
    (start : Fin k → V) : (blocksWord f T r start).length = blockLength r T := by
  simp [blocksWord]

lemma blocksWord_get {k : ℕ} (f : V → V) (T : ℕ) (r : Fin k → ℕ)
    (start : Fin k → V) (i : Fin k) (j : Fin (r i + T)) :
    (blocksWord f T r start)[(blockPosition r T i j).val]'(by
      rw [blocksWord_length]; exact (blockPosition r T i j).isLt) =
        f^[j.val] (start i) := by
  simp only [blocksWord, List.getElem_ofFn]
  let e : (Σ i : Fin k, Fin (r i + T)) ≃ Fin (blockLength r T) := finSigmaFinEquiv
  change f^[((e.symm (e ⟨i, j⟩)).2.val)] (start (e.symm (e ⟨i, j⟩)).1) = _
  exact congrArg (fun p : Σ i : Fin k, Fin (r i + T) =>
    f^[p.2.val] (start p.1)) (e.symm_apply_apply ⟨i, j⟩)

/-- All selected prefix slots embed into distinct completed-block positions. -/
def prefixPosition {k : ℕ} (r : Fin k → ℕ) (T : ℕ) :
    (Σ i : Fin k, Fin (r i)) ↪ Fin (blockLength r T) :=
  (Function.Embedding.sigmaMap (Function.Embedding.refl (Fin k))
    (fun _ => Fin.castAddEmb T)).trans finSigmaFinEquiv.toEmbedding

lemma prefixPosition_apply {k : ℕ} (r : Fin k → ℕ) (T : ℕ)
    (p : Σ i : Fin k, Fin (r i)) :
    prefixPosition r T p = blockPosition r T p.1 (Fin.castAdd T p.2) := rfl

/-- Inventory used by the completed blocks, counting repetitions literally. -/
def blockUse [DecidableEq V] {k : ℕ} (f : V → V) (T : ℕ)
    (r : Fin k → ℕ) (start : Fin k → V) (v : V) : ℕ :=
  ∑ i, ∑ j : Fin (r i + T), if f^[j.val] (start i) = v then 1 else 0

lemma blocksWord_count [DecidableEq V] {k : ℕ} (f : V → V) (T : ℕ)
    (r : Fin k → ℕ) (start : Fin k → V) (v : V) :
    (blocksWord f T r start).count v = blockUse f T r start v := by
  rw [blocksWord, count_ofFn]
  change (∑ q : Fin (blockLength r T),
    (fun p : Σ i : Fin k, Fin (r i + T) =>
      if f^[p.2.val] (start p.1) = v then 1 else 0) (finSigmaFinEquiv.symm q)) = _
  let e : (Σ i : Fin k, Fin (r i + T)) ≃ Fin (blockLength r T) := finSigmaFinEquiv
  have hs := e.symm.sum_comp
    (fun p : Σ i : Fin k, Fin (r i + T) =>
      if f^[p.2.val] (start p.1) = v then (1 : ℕ) else 0)
  exact hs.trans (by simp only [Fintype.sum_sigma, blockUse])

/-- The completed blocks plus any filler retain their exact literal labels. -/
lemma read_block_position {k : ℕ} (f : V → V) (T : ℕ) (r : Fin k → ℕ)
    (start : Fin k → V) (filler : List V)
    (hne : 0 < (blocksWord f T r start ++ filler).length)
    (i : Fin k) (j : Fin (r i + T)) :
    circularRead (blocksWord f T r start ++ filler) hne
      (blockPosition r T i j).val = f^[j.val] (start i) := by
  have hlt : (blockPosition r T i j).val < (blocksWord f T r start).length := by
    rw [blocksWord_length]
    exact (blockPosition r T i j).isLt
  have hr := circularRead_embedded ([] : List V) (blocksWord f T r start) filler
    (blockPosition r T i j).val hlt (by simpa using hne)
  simpa only [List.nil_append, List.length_nil, Nat.zero_add, blocksWord_get] using hr

/-- Appending filler after completed suffixes preserves every selected start. -/
theorem block_prefix_good {k : ℕ} (f : V → V) (T : ℕ) (r : Fin k → ℕ)
    (start : Fin k → V) (filler : List V)
    (hne : 0 < (blocksWord f T r start ++ filler).length)
    (p : Σ i : Fin k, Fin (r i)) :
    Good f T (blocksWord f T r start ++ filler) hne (prefixPosition r T p).val := by
  intro t ht
  let jt : Fin (r p.1 + T) := ⟨p.2.val + t, by have := p.2.isLt; omega⟩
  have hpos : (prefixPosition r T p).val + t = (blockPosition r T p.1 jt).val := by
    rw [prefixPosition_apply]
    simp only [blockPosition, finSigmaFinEquiv_apply, Fin.coe_castAdd]
    dsimp [jt]
    omega
  rw [hpos, read_block_position, prefixPosition_apply, read_block_position]
  simp only [jt, Fin.coe_castAdd]
  rw [Nat.add_comm p.2.val t, Function.iterate_add_apply]

/-- The complete literal circular-word construction for a finite family of
    protected orbit prefixes. The only resource premise is its actual usage.
    This theorem does not assume that any host or selected-start embedding exists. -/
theorem assemble_blocks [Fintype V] [DecidableEq V] {k : ℕ}
    (f : V → V) (T : ℕ) (r : Fin k → ℕ) (start : Fin k → V) (m : V → ℕ)
    (hcapacity : ∀ v, blockUse f T r start v ≤ m v)
    (hN : 0 < ∑ v, m v) :
    ∃ w : List V, ∃ hne : 0 < w.length,
      (∀ v, w.count v = m v) ∧
      ∃ starts : (Σ i : Fin k, Fin (r i)) ↪ Fin w.length,
        ∀ p, circularRead w hne (starts p).val = f^[p.2.val] (start p.1) ∧
          Good f T w hne (starts p).val := by
  classical
  let filler := inventoryWord (fun v => m v - blockUse f T r start v)
  let w := blocksWord f T r start ++ filler
  have hcounts : ∀ v, w.count v = m v := by
    intro v
    simp only [w, List.count_append, blocksWord_count]
    rw [show filler.count v = m v - blockUse f T r start v by
      exact inventoryWord_count _ v]
    exact Nat.add_sub_of_le (hcapacity v)
  have hne : 0 < w.length := by
    have hs := sum_counts w
    simp only [hcounts] at hs
    omega
  let emb := (prefixPosition r T).trans
    (Fin.castLEEmb (show blockLength r T ≤ w.length by
      simp only [w, List.length_append, blocksWord_length]; omega))
  refine ⟨w, hne, hcounts, emb, ?_⟩
  intro p
  have hval : (emb p).val = (prefixPosition r T p).val := rfl
  constructor
  · rw [hval, prefixPosition_apply]
    exact read_block_position f T r start filler hne p.1 (Fin.castAdd T p.2)
  · rw [hval]
    exact block_prefix_good f T r start filler hne p

end OneRing.Circle.Inventory
