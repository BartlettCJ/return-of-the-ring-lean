import OneRing.GeneralAggregateGate

/-! The endpoint unit quota for a real core of exactly one selected unit. -/
namespace OneRing.GeneralAggregate.Gate
open Matrix Representation Function
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

lemma old_row_real (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f) (g h : V → ℝ) (b : BaseArc V) :
    (Box.realMatrix (A f connected T S y hy) *ᵥ pack g h) (.inl b) =
      (Representation.A f T *ᵥ pack g h) b +
        ∑ v, (correction f connected T S y hy (.h v) b : ℝ) * h v := by
  change (∑ e, ((Representation.A f T b e + correction f connected T S y hy e b : ℤ) : ℝ) *
    pack g h e) = _
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [← ForcedEndpoint.A_cast]
  congr 1
  rw [sum_extraArc]
  simp [correction, pack]

lemma gate_row_real (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f) (g h : V → ℝ) :
    (Box.realMatrix (A f connected T S y hy) *ᵥ pack g h) (.inr ()) = -(∑ v ∈ S, h v) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_extraArc]
  simp [Box.realMatrix, A, selected, pack, Finset.sum_neg_distrib]

lemma old_row_le_integer (f : V → V)
    (connected : ∀ u v, Kernel.SameComponent f u v) (T : ℕ)
    (S : Finset V) (y : V) (hy : y ∈ periodicPts f)
    (x : ExtraArc V → ℤ) (hx : ∀ e, 0 ≤ x e) (b : BaseArc V) :
    (Representation.A f T *ᵥ x) b ≤ (A f connected T S y hy *ᵥ x) (.inl b) := by
  apply Finset.sum_le_sum
  intro e he
  change Representation.A f T b e * x e ≤
    (Representation.A f T b e + correction f connected T S y hy e b) * x e
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (correction_nonneg f connected T S y hy e b)) (hx e)

/-- Theorem A for a witness with selected endpoint mass exactly one.
The selected jumps may land at arbitrary phases of the component's cycle. -/
theorem integer_core_of_unit_mass [Nonempty V]
    (f : V → V) (connected : ∀ u v, Kernel.SameComponent f u v)
    (T : ℕ) (a m : V → ℕ) (g h : V → ℝ)
    (hc : CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h)
    (S : Finset V) (hheads : ∀ v ∈ S, f^[T+1] v ∈ periodicPts f)
    (hmass : (∑ v ∈ S, h v) = 1) :
    ∃ gi hi : V → ℕ, CoreCertificate f T a m gi hi ∧ 1 ≤ ∑ v ∈ S, hi v := by
  classical
  have hex : ∃ v ∈ S, 0 < h v := by
    by_contra hn
    push_neg at hn
    have hs := Finset.sum_nonpos hn
    linarith
  obtain ⟨v₀, hv₀, hpos⟩ := hex
  let y := f^[T+1] v₀
  have hy : y ∈ periodicPts f := hheads v₀ hv₀
  let δ : ℝ := ∑ v, if v ∈ S ∧ f^[T+1] v ≠ y then h v else 0
  have hδ : δ < 1 := by
    rw [← hmass]
    have hsum : (∑ v ∈ S, h v) = ∑ v, if v ∈ S then h v else 0 := by simp
    rw [hsum]
    apply Finset.sum_lt_sum
    · intro v hv
      by_cases hvS : v ∈ S
      · by_cases he : f^[T+1] v = y
        · simp only [hvS, he, ne_eq, not_true_eq_false, and_false, if_false, if_true]
          exact hc.2.1 v
        · simp only [hvS, he, ne_eq, not_false_eq_true, and_self, if_true, le_refl]
      · simp [hvS]
    · refine ⟨v₀, Finset.mem_univ _, ?_⟩
      simpa only [hv₀, show f^[T+1] v₀ = y from rfl, ne_eq, not_true_eq_false,
        and_false, if_false, if_true] using hpos
  let ai : V → ℤ := fun v => a v
  let mi : V → ℤ := fun v => m v
  have hrows : ∀ b, (Box.realMatrix (A f connected T S y hy) *ᵥ pack g h) b ≤
      (budget ai mi b : ℝ) + δ * (cycleVector f b : ℝ) := by
    intro b
    cases b with
    | inl b =>
      rw [old_row_real]
      have horig := ((coreCertificate_iff_matrix f T _ _ g h).mp hc).2.2 b
      have hcorr : (∑ v, (correction f connected T S y hy (.h v) b : ℝ) * h v) ≤
          δ * (Kernel.cycleVector (R := ℤ) f b : ℝ) := by
        calc
          _ ≤ ∑ v, (if v ∈ S ∧ f^[T+1] v ≠ y then (Kernel.cycleVector (R := ℤ) f b : ℝ) else 0) * h v := by
            apply Finset.sum_le_sum
            intro v hv
            apply mul_le_mul_of_nonneg_right _ (hc.2.1 v)
            exact_mod_cast correction_le f connected T S y hy v b
          _ = δ * (Kernel.cycleVector (R := ℤ) f b : ℝ) := by
            dsimp [δ]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro v hv
            split_ifs <;> ring
      have hb : (Representation.budget (fun v => (a v : ℝ)) (fun v => (m v : ℝ))) b =
          (budget ai mi (.inl b) : ℝ) := by
        cases b <;> simp [budget, Representation.budget, ai, mi]
      rw [hb] at horig
      exact add_le_add horig hcorr
    | inr u =>
      cases u
      rw [gate_row_real, hmass]
      simp [budget, cycleVector]
  have hz : ∀ b : GArc V, cycleVector f b = 0 ∨ cycleVector f b = 1 := by
    intro b
    cases b with
    | inl b => exact Kernel.cycleVector_binary f b
    | inr u => exact Or.inl rfl
  have hyone : cycleVector f (.inl (.cap y)) = 1 := by
    simp [cycleVector, Kernel.cycleVector, hy]
  obtain ⟨x, hx, hxr⟩ := integer_of_strict_unit_relaxation
    (B f y) (D f T S) (A f connected T S y hy) (budget ai mi) (cycleVector f)
    (.inl (.cap y)) (joined_totallyUnimodular f T S y)
    (incidence_mul_A f connected T S y hy hheads) (cycle_boundary_zero f y)
    hz hyone (gate_kernel f connected y) (pack g h)
    (by intro e; cases e with
        | g v => exact hc.1 v
        | h v => exact hc.2.1 v) δ hδ hrows
  let gi : V → ℤ := fun v => x (.g v)
  let hi : V → ℤ := fun v => x (.h v)
  have hp : pack gi hi = x := pack_eta x
  have hgi : ∀ v, 0 ≤ gi v := fun v => hx (.g v)
  have hhi : ∀ v, 0 ≤ hi v := fun v => hx (.h v)
  have hcoreRows : ∀ b, (Representation.A f T *ᵥ pack gi hi) b ≤ Representation.budget ai mi b := by
    intro b
    rw [hp]
    exact (old_row_le_integer f connected T S y hy x hx b).trans (hxr (.inl b))
  have hci : CoreCertificate f T ai mi gi hi := by
    refine ⟨hgi, hhi, ?_, ?_, ?_⟩
    · intro v
      have he := hcoreRows (.dem v)
      rw [A_mulVec_dem, Representation.budget] at he
      omega
    · intro v
      have he := hcoreRows (.mat v)
      rw [A_mulVec_mat, Representation.budget] at he
      omega
    · intro v
      simpa only [A_mulVec_cap, Representation.budget] using hcoreRows (.cap v)
  have hsum : (1 : ℤ) ≤ ∑ v ∈ S, hi v := by
    have he := hxr (.inr ())
    rw [← hp, gate_row] at he
    change -(∑ v ∈ S, hi v) ≤ -1 at he
    omega
  refine ⟨fun v => (gi v).toNat, fun v => (hi v).toNat,
    coreCertificate_toNat f T a m gi hi hci, ?_⟩
  have hsum' : (1 : ℤ) ≤ ∑ v ∈ S, ((hi v).toNat : ℤ) := by
    simpa only [Int.toNat_of_nonneg (hhi _)] using hsum
  exact_mod_cast hsum'

#print axioms integer_core_of_unit_mass
end OneRing.GeneralAggregate.Gate
