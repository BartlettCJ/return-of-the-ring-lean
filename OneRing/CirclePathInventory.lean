import OneRing.CircleInventory
import OneRing.CirclePaths
import OneRing.PrunedGraph
import OneRing.Certificate

/-!
# Exact inventory of the constructed paths and complete certificate sufficiency

The path cover is derived from the numerical certificate. Its bijection
accounts for every prefix slot once; the endpoint fibres account for K_T h.
The final host is a literal modulo-indexed circular list with exact inventory.
-/

open scoped BigOperators
open Function

namespace OneRing.Circle.Inventory

variable {V S : Type*} [DecidableEq V]

/-- Cardinality written as a finite indicator sum, convenient for exact inventory. -/
def labelCount [Fintype S] (label : S → V) (v : V) : ℕ :=
  ∑ s, if label s = v then 1 else 0

lemma labelCount_eq_card [Fintype S] (label : S → V) (v : V) :
    labelCount label v = Fintype.card {s // label s = v} := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

lemma push_labelCount [Fintype V] [Fintype S] (f : V → V) (label : S → V) (v : V) :
    OneRing.push f (labelCount label) v = labelCount (f ∘ label) v := by
  classical
  unfold OneRing.push labelCount
  calc
    _ = ∑ y, ∑ s, if label s = y ∧ f y = v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hfy : f y = v <;> simp [hfy]
    _ = ∑ s, ∑ y, if label s = y ∧ f y = v then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_eq_single (label s)]
      · simp [Function.comp_apply]
      · intro y hy hne
        simp [Ne.symm hne]
      · simp

lemma orbitSum_labelCount [Fintype V] [Fintype S]
    (f : V → V) (T : ℕ) (label : S → V) (v : V) :
    orbitSum f T (labelCount label) v =
      ∑ s, ∑ j : Fin (T + 1), if f^[j.val] (label s) = v then 1 else 0 := by
  unfold orbitSum
  simp_rw [push_labelCount]
  unfold labelCount
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq V] in
/-- Finite orbit words split exactly at an arbitrary position. -/
lemma orbitWord_append (f : V → V) (start : V) (n m : ℕ) :
    orbitWord f start (n + m) = orbitWord f start n ++ orbitWord f (f^[n] start) m := by
  unfold orbitWord
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [Fin.coe_natAdd]
  rw [Nat.add_comm n j.val, Function.iterate_add_apply]

lemma orbitWord_count (f : V → V) (start : V) (n : ℕ) (v : V) :
    (orbitWord f start n).count v =
      ∑ j : Fin n, if f^[j.val] start = v then 1 else 0 :=
  count_ofFn _ _

/-- Inventory balance of one completed path: adding its endpoint once to
    the completed block equals its prefix plus the endpoint's 0..T orbit.
    This avoids any subtraction of possibly zero natural counts. -/
lemma orbit_block_count_balance (f : V → V) (start endpoint : V)
    (r T : ℕ) (hr : 0 < r) (hend : f^[r - 1] start = endpoint) (v : V) :
    (orbitWord f start (r + T)).count v + (if endpoint = v then 1 else 0) =
      (orbitWord f start r).count v + (orbitWord f endpoint (T + 1)).count v := by
  cases r with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one] at hend
    have he : n + 1 + T = n + (T + 1) := by omega
    rw [he, orbitWord_append f start n (T + 1), orbitWord_append f start n 1]
    rw [hend]
    simp only [List.count_append]
    have hsingle : (orbitWord f endpoint 1).count v = (if endpoint = v then 1 else 0) := by
      rw [orbitWord_count]
      simp only [Fin.sum_univ_one, Fin.val_zero, Function.iterate_zero_apply]
    rw [hsingle]
    omega

/-- Exact total inventory relation for any nonempty orbit-prefix family. -/
theorem blockUse_balance [Fintype V] {k : ℕ}
    (f : V → V) (T : ℕ) (r : Fin k → ℕ) (start endpoint : Fin k → V)
    (hr : ∀ i, 0 < r i) (hend : ∀ i, f^[r i - 1] (start i) = endpoint i) (v : V) :
    blockUse f T r start v + labelCount endpoint v =
      labelCount (fun p : Σ i : Fin k, Fin (r i) => f^[p.2.val] (start p.1)) v +
        orbitSum f T (labelCount endpoint) v := by
  rw [orbitSum_labelCount]
  simp only [blockUse, labelCount, Fintype.sum_sigma]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [orbitWord_count] using
    orbit_block_count_balance f (start i) (endpoint i) (r i) T (hr i) (hend i) v

section PathCover

attribute [local instance] Classical.propDecidable
variable [Fintype S] [DecidableEq S]

/-- Enumeration used only to put the finitely many path blocks in an order. -/
noncomputable def endpointEnum (next : S → Option S) :
    Fin (Fintype.card (Endpoint next)) ≃ Endpoint next :=
  (Fintype.equivFin (Endpoint next)).symm

noncomputable def indexedLength {next : S → Option S} (cover : PathCover next)
    (i : Fin (Fintype.card (Endpoint next))) : ℕ := cover.length (endpointEnum next i)

noncomputable def indexedStart {next : S → Option S} (cover : PathCover next)
    (label : S → V) (i : Fin (Fintype.card (Endpoint next))) : V :=
  label (cover.start (endpointEnum next i))

noncomputable def indexedEndpoint (next : S → Option S) (label : S → V)
    (i : Fin (Fintype.card (Endpoint next))) : V := label (endpointEnum next i).val

/-- The ordered path-prefix slots still biject with ALL original physical slots. -/
noncomputable def indexedPathEquiv {next : S → Option S} (cover : PathCover next) :
    (Σ i : Fin (Fintype.card (Endpoint next)), Fin (indexedLength cover i)) ≃ S :=
  (endpointEnum next).sigmaCongrLeft.trans cover.equiv

omit [DecidableEq V] in
lemma indexedPathEquiv_label {next : S → Option S} (cover : PathCover next)
    (f : V → V) (label : S → V) (hr : Respects f label next)
    (p : Σ i : Fin (Fintype.card (Endpoint next)), Fin (indexedLength cover i)) :
    label (indexedPathEquiv cover p) = f^[p.2.val] (indexedStart cover label p.1) :=
  cover.labels f label hr (endpointEnum next p.1) p.2

lemma indexed_prefix_count {next : S → Option S} (cover : PathCover next)
    (f : V → V) (label : S → V) (hr : Respects f label next) (v : V) :
    labelCount (fun p : Σ i : Fin (Fintype.card (Endpoint next)), Fin (indexedLength cover i) =>
      f^[p.2.val] (indexedStart cover label p.1)) v = labelCount label v := by
  unfold labelCount
  have hlabels : ∀ p, f^[p.2.val] (indexedStart cover label p.1) =
      label (indexedPathEquiv cover p) := fun p => (indexedPathEquiv_label cover f label hr p).symm
  simp_rw [hlabels]
  exact (indexedPathEquiv cover).sum_comp (fun s => if label s = v then 1 else 0)

lemma indexed_endpoint_count {next : S → Option S} (label : S → V) (h : V → ℕ)
    (hcounts : ∀ v, Fintype.card {s // next s = none ∧ label s = v} = h v) (v : V) :
    labelCount (indexedEndpoint next label) v = h v := by
  unfold labelCount indexedEndpoint
  rw [(endpointEnum next).sum_comp (fun e => if label e.val = v then (1 : ℕ) else 0)]
  change labelCount (fun e : Endpoint next => label e.val) v = _
  rw [labelCount_eq_card]
  let ef : {e : Endpoint next // label e.val = v} ≃
      {s // next s = none ∧ label s = v} :=
    { toFun := fun e => ⟨e.val.val, e.val.property, e.property⟩
      invFun := fun s => ⟨⟨s.val, s.property.1⟩, s.property.2⟩
      left_inv := by intro e; rfl
      right_inv := by intro s; rfl }
  rw [Fintype.card_congr ef]
  exact hcounts v

/-- The constructed completed paths use EXACTLY g + K_T h copies of each
    label, after pruning. In particular suffixes are charged only once. -/
theorem pathCover_inventory [Fintype V] {next : S → Option S} (cover : PathCover next)
    (f : V → V) (T : ℕ) (label : S → V) (g h : V → ℕ)
    (hr : Respects f label next)
    (hprefix : ∀ v, Fintype.card {s // label s = v} = g v + h v)
    (hendpoints : ∀ v, Fintype.card {s // next s = none ∧ label s = v} = h v) (v : V) :
    blockUse f T (indexedLength cover) (indexedStart cover label) v =
      g v + orbitSum f T h v := by
  have hpos : ∀ i, 0 < indexedLength cover i := fun i => cover.positive (endpointEnum next i)
  have he : ∀ i, f^[indexedLength cover i - 1] (indexedStart cover label i) =
      indexedEndpoint next label i := fun i => cover.end_label f label hr (endpointEnum next i)
  have hbal := blockUse_balance f T (indexedLength cover) (indexedStart cover label)
    (indexedEndpoint next label) hpos he v
  have hendpoint : labelCount (indexedEndpoint next label) = h :=
    funext (indexed_endpoint_count label h hendpoints)
  rw [hendpoint, indexed_prefix_count cover f label hr v, labelCount_eq_card, hprefix] at hbal
  omega

/-- A complete terminating labelled prefix graph produces an actual circular
    host. Exact inventory and every distinct good start are derived here. -/
theorem terminating_graph_hasHost [Fintype V]
    (f : V → V) (T : ℕ) (a m g h : V → ℕ) (label : S → V)
    (next : S → Option S) (hadmissible : Admissible f label h next)
    (hterm : ∀ s, Terminates next s)
    (hprefix : ∀ v, Fintype.card {s // label s = v} = g v + h v)
    (hc : CoreCertificate f T a m g h) (hN : 0 < ∑ v, m v) :
    HasHost f T a m := by
  classical
  obtain ⟨cover⟩ := path_cover_exists next hadmissible.1 hterm
  have hcapacity : ∀ v, blockUse f T (indexedLength cover) (indexedStart cover label) v ≤ m v := by
    intro v
    rw [pathCover_inventory cover f T label g h hadmissible.2.1 hprefix hadmissible.2.2 v]
    exact hc.2.2.2.2 v
  obtain ⟨w, hw, hcounts, starts, hstarts⟩ := assemble_blocks f T
    (indexedLength cover) (indexedStart cover label) m hcapacity hN
  let allStarts : S ↪ Fin w.length := (indexedPathEquiv cover).symm.toEmbedding.trans starts
  have hstart : ∀ s, circularRead w hw (allStarts s).val = label s ∧
      Good f T w hw (allStarts s).val := by
    intro s
    have hs := hstarts ((indexedPathEquiv cover).symm s)
    have hl := indexedPathEquiv_label cover f label hadmissible.2.1
      ((indexedPathEquiv cover).symm s)
    rw [Equiv.apply_symm_apply] at hl
    exact ⟨hs.1.trans hl.symm, hs.2⟩
  refine ⟨w, hw, hcounts, ?_⟩
  intro v
  let goodEmb : {s : S // label s = v} ↪
      {i : Fin w.length // circularRead w hw i.val = v ∧ Good f T w hw i.val} :=
    { toFun := fun s => ⟨allStarts s.val, (hstart s.val).1.trans s.property, (hstart s.val).2⟩
      inj' := by
        intro s t heq
        apply Subtype.ext
        apply allStarts.injective
        exact congrArg Subtype.val heq }
  have hle := Fintype.card_le_of_injective goodEmb goodEmb.injective
  rw [hprefix] at hle
  exact (hc.2.2.1 v).trans hle

end PathCover

end OneRing.Circle.Inventory

namespace OneRing

open scoped BigOperators

/-- Full sufficiency of alternative (ii), with every nontrivial construction
    discharged by checked proofs. The inventory may have zero coordinates,
    T may be zero, and no prefix slot or endpoint need exist. -/
theorem numericCertificate_hasHost {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V) (T : ℕ) (a m g h : V → ℕ)
    (hN : 0 < ∑ v, m v) (hc : NumericCertificate f T a m g h) :
    HasHost f T a m := by
  classical
  obtain ⟨g', _, hcore, next, hadmissible, hterm⟩ :=
    Circle.pruned_terminating_graph f T a m g h hc.1 hc.2
  exact Circle.Inventory.terminating_graph_hasHost f T a m g' h Circle.prefixLabel
    next hadmissible hterm (Circle.card_prefix_label g' h) hcore hN

end OneRing

#print axioms OneRing.Circle.Inventory.pathCover_inventory
#print axioms OneRing.Circle.Inventory.terminating_graph_hasHost
#print axioms OneRing.numericCertificate_hasHost
