import OneRing.Representation
import OneRing.UnicyclicBox

/-!
# The forced-endpoint theorem for the actual functional-trajectory matrix

All network, matrix and kernel hypotheses are discharged here from a finite
nonempty functional component. The result even permits simultaneous arbitrary
nonnegative integer lower bounds on g and h; the paper uses either zero lower
bounds or one bound h_y >= 1. No integral certificate is a premise.
-/

namespace OneRing.ForcedEndpoint

open Matrix Representation
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Fintype V] [Nonempty V] in
/-- The joined 5q-column matrix is a genuine reduced directed incidence matrix. -/
theorem joined_totallyUnimodular (f : V → V) (T : ℕ) (omitted : Vertex V) :
    (Matrix.fromCols (reducedD (R := ℤ) f T omitted)
      (Kernel.reducedIncidence f omitted)).IsTotallyUnimodular := by
  let tails : ExtraArc V ⊕ BaseArc V → Vertex V :=
    Sum.elim extraTail Kernel.tail
  let heads : ExtraArc V ⊕ BaseArc V → Vertex V :=
    Sum.elim (extraHead f T) (Kernel.head f)
  have heq : Matrix.fromCols (reducedD (R := ℤ) f T omitted)
      (Kernel.reducedIncidence f omitted) =
      (Flow.incidence tails heads).submatrix Subtype.val id := by
    ext v e
    cases e <;> rfl
  rw [heq]
  exact Flow.reducedIncidence_totallyUnimodular tails heads Subtype.val

omit [Fintype V] [Nonempty V] in
lemma A_cast (f : V → V) (T : ℕ) :
    Box.realMatrix (A (R := ℤ) f T) = A (R := ℝ) f T := by
  ext e j
  cases e <;> cases j <;> simp [A, Box.realMatrix]

omit [Fintype V] [DecidableEq V] [Nonempty V] in
lemma budget_cast (a m : V → ℤ) :
    Box.realVector (budget a m) = budget (Box.realVector a) (Box.realVector m) := by
  ext e
  cases e <;> simp [budget, Box.realVector]

/-- Genuine integer reconstruction for the actual trajectory inequalities
with any prescribed nonnegative integer lower bounds on the 2q variables. -/
theorem integer_certificate_with_lower_bounds
    (f : V → V) (connected : ∀ v w, Kernel.SameComponent f v w)
    (T : ℕ) (a m : V → ℤ) (lower : ExtraArc V → ℤ)
    (hlower : ∀ e, 0 ≤ lower e)
    (g h : V → ℝ)
    (hc : CoreCertificate f T (Box.realVector a) (Box.realVector m) g h)
    (hl : ∀ e, (lower e : ℝ) ≤ pack g h e) :
    ∃ gi hi : V → ℤ, CoreCertificate f T a m gi hi ∧
      (∀ e, lower e ≤ pack gi hi e) ∧
      (∀ v, gi v ≤ m v ∧ hi v ≤ m v) := by
  classical
  obtain ⟨v₀, _, hchosen⟩ := Kernel.exists_cycleVector_one (R := ℤ) f
  let chosen : BaseArc V := .cap v₀
  let omitted : Vertex V := .J v₀
  let B := Kernel.reducedIncidence (R := ℤ) f omitted
  let D := reducedD (R := ℤ) f T omitted
  let upper := pack m m
  have hbounds := certificate_coordinate_bounds f T
    (Box.realVector a) (Box.realVector m) g h hc
  have hfeas : Box.Feasible (A (R := ℤ) f T) (budget a m) lower upper (pack g h) := by
    constructor
    · intro e
      constructor
      · exact hl e
      · cases e with
        | g v => exact (hbounds v).2.2.2.1
        | h v => exact (hbounds v).2.2.2.2
    · intro e
      rw [A_cast]
      have he := ((coreCertificate_iff_matrix f T
        (Box.realVector a) (Box.realVector m) g h).mp hc).2.2 e
      simpa only [← budget_cast] using he
  have hk : ∀ w : BaseArc V → ℤ, B *ᵥ w = 0 →
      ∃ c : ℤ, ∀ e, w e = c * Kernel.cycleVector f e := by
    intro w hw
    exact (Kernel.reducedIncidence_kernel_iff f connected omitted w).mp hw
  obtain ⟨x, hxbox, hxrows, _⟩ := Box.integer_box_of_network_kernel
    B D (A (R := ℤ) f T) (budget a m) lower upper
    (Kernel.cycleVector f) chosen (joined_totallyUnimodular f T omitted)
    (reducedIncidence_mul_A f T omitted) (Kernel.cycleVector_binary f) hchosen hk
    (pack g h) hfeas
  let gi : V → ℤ := fun v => x (.g v)
  let hi : V → ℤ := fun v => x (.h v)
  have hp : pack gi hi = x := pack_eta x
  have hgi : ∀ v, 0 ≤ gi v := fun v => (hlower (.g v)).trans (hxbox (.g v)).1
  have hhi : ∀ v, 0 ≤ hi v := fun v => (hlower (.h v)).trans (hxbox (.h v)).1
  have hrows : ∀ e, (A (R := ℤ) f T *ᵥ pack gi hi) e ≤ budget a m e := by
    simpa only [hp] using hxrows
  refine ⟨gi, hi, ⟨hgi, hhi, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    have he := hrows (.dem v)
    rw [A_mulVec_dem, budget] at he
    omega
  · intro v
    have he := hrows (.mat v)
    rw [A_mulVec_mat, budget] at he
    omega
  · intro v
    simpa only [A_mulVec_cap, budget] using hrows (.cap v)
  · intro e
    rw [hp]
    exact (hxbox e).1
  · intro v
    exact ⟨(hxbox (.g v)).2, (hxbox (.h v)).2⟩

omit [Nonempty V] in
lemma push_cast (f : V → V) (x : V → ℤ) (v : V) :
    OneRing.push f (Box.realVector x) v = ((OneRing.push f x v : ℤ) : ℝ) := by
  simp [OneRing.push, Box.realVector]

omit [Nonempty V] in
lemma orbitSum_cast (f : V → V) (T : ℕ) (x : V → ℤ) (v : V) :
    orbitSum f T (Box.realVector x) v = ((orbitSum f T x v : ℤ) : ℝ) := by
  simp only [orbitSum, push_cast, Int.cast_sum]

omit [Nonempty V] in
/-- Integer and real interpretations of the stated certificate agree under casting. -/
theorem coreCertificate_cast (f : V → V) (T : ℕ) (a m g h : V → ℤ) :
    CoreCertificate f T (Box.realVector a) (Box.realVector m)
      (Box.realVector g) (Box.realVector h) ↔ CoreCertificate f T a m g h := by
  simp only [CoreCertificate, push_cast, orbitSum_cast, Box.realVector]
  norm_cast

/-- Part (a) of v1.32 Theorem 4.2, with all flow/kernel hypotheses discharged. -/
theorem unforced_real_iff_integer
    (f : V → V) (connected : ∀ v w, Kernel.SameComponent f v w)
    (T : ℕ) (a m : V → ℤ) :
    (∃ g h : V → ℝ, CoreCertificate f T (Box.realVector a) (Box.realVector m) g h) ↔
      ∃ g h : V → ℤ, CoreCertificate f T a m g h := by
  constructor
  · rintro ⟨g, h, hc⟩
    have hl : ∀ e : ExtraArc V, ((0 : ℤ) : ℝ) ≤ pack g h e := by
      intro e
      cases e with
      | g v => simpa [pack] using hc.1 v
      | h v => simpa [pack] using hc.2.1 v
    obtain ⟨gi, hi, hci, _, _⟩ := integer_certificate_with_lower_bounds
      f connected T a m (fun _ => 0) (by simp) g h hc hl
    exact ⟨gi, hi, hci⟩
  · rintro ⟨g, h, hc⟩
    exact ⟨Box.realVector g, Box.realVector h, (coreCertificate_cast f T a m g h).mpr hc⟩

/-- Part (b), in the stronger form allowing the selected endpoint anywhere
in the component. In particular it applies to every cycle vertex as stated
in the paper. The extra requirement is an actual variable lower bound. -/
theorem forced_real_iff_integer
    (f : V → V) (connected : ∀ v w, Kernel.SameComponent f v w)
    (T : ℕ) (a m : V → ℤ) (y : V) :
    (∃ g h : V → ℝ, CoreCertificate f T (Box.realVector a) (Box.realVector m) g h ∧
      1 ≤ h y) ↔
      ∃ g h : V → ℤ, CoreCertificate f T a m g h ∧ 1 ≤ h y := by
  classical
  constructor
  · rintro ⟨g, h, hc, hy⟩
    let lower : ExtraArc V → ℤ := fun e => if e = .h y then 1 else 0
    have hn : ∀ e, 0 ≤ lower e := by intro e; simp only [lower]; split_ifs <;> omega
    have hl : ∀ e, (lower e : ℝ) ≤ pack g h e := by
      intro e
      cases e with
      | g v => simpa [lower, pack] using hc.1 v
      | h v =>
        by_cases hv : v = y
        · subst v
          simpa [lower, pack] using hy
        · simpa [lower, pack, hv] using hc.2.1 v
    obtain ⟨gi, hi, hci, hli, _⟩ := integer_certificate_with_lower_bounds
      f connected T a m lower hn g h hc hl
    exact ⟨gi, hi, hci, by simpa [lower, pack] using hli (.h y)⟩
  · rintro ⟨g, h, hc, hy⟩
    refine ⟨Box.realVector g, Box.realVector h, (coreCertificate_cast f T a m g h).mpr hc, ?_⟩
    dsimp [Box.realVector]
    exact_mod_cast hy

#print axioms integer_certificate_with_lower_bounds
#print axioms unforced_real_iff_integer
#print axioms forced_real_iff_integer

end OneRing.ForcedEndpoint
