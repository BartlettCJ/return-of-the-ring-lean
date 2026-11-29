import OneRing.CircleElimination
import Mathlib.Data.Fintype.Sigma

/-!
# Complete path decomposition of a terminating partial injection

For every endpoint, its incoming chain has a unique maximal depth.  Taking
that chain from its furthest position gives a finite path.  The constructed
sigma equivalence proves that these paths cover every physical position
exactly once, rather than assuming a path decomposition.
-/

namespace OneRing.Circle

variable {S V : Type*}

/-- An exact finite path to an endpoint, recording the number of arrows. -/
inductive EndsAt (next : S → Option S) : S → ℕ → S → Prop
  | zero {x} : next x = none → EndsAt next x 0 x
  | succ {x y n e} : next x = some y → EndsAt next y n e → EndsAt next x (n + 1) e

theorem Terminates.exists_endsAt {next : S → Option S} {x : S}
    (h : Terminates next x) : ∃ n e, EndsAt next x n e := by
  induction h with
  | stop he => exact ⟨0, _, .zero he⟩
  | step he _ ih =>
    obtain ⟨n, e, hn⟩ := ih
    exact ⟨n + 1, e, .succ he hn⟩

theorem EndsAt.endpoint {next : S → Option S} {x e : S} {n : ℕ}
    (h : EndsAt next x n e) : next e = none := by
  induction h with
  | zero he => exact he
  | succ _ _ ih => exact ih

theorem EndsAt.unique {next : S → Option S} {x e d : S} {n m : ℕ}
    (h : EndsAt next x n e) (h' : EndsAt next x m d) : n = m ∧ e = d := by
  induction h generalizing m d with
  | zero he =>
    cases h' with
    | zero _ => exact ⟨rfl, rfl⟩
    | succ he' _ => rw [he] at he'; contradiction
  | succ he ht ih =>
    cases h' with
    | zero he' => rw [he'] at he; contradiction
    | succ he' ht' =>
      have heq := Option.some.inj (he.symm.trans he')
      subst heq
      obtain ⟨hn, hend⟩ := ih ht'
      exact ⟨congrArg (· + 1) hn, hend⟩

/-- Indegree at most one makes a start uniquely determined by its endpoint
and exact distance from that endpoint. -/
theorem EndsAt.source_unique {next : S → Option S} (hinj : PartialInjective next)
    {x y e : S} {n : ℕ} (h : EndsAt next x n e) (h' : EndsAt next y n e) : x = y := by
  induction h generalizing y with
  | zero he =>
    cases h'
    rfl
  | @succ x x' n e he ht ih =>
    cases h' with
    | @succ y y' _ _ he' ht' =>
      have htail : x' = y' := ih ht'
      exact hinj x y x' he (by simpa [← htail] using he')

theorem EndsAt.iterate {next : S → Option S} {x e : S} {n : ℕ}
    (h : EndsAt next x n e) : (nextTotal next)^[n] x = e := by
  induction h with
  | zero _ => rfl
  | succ he ht ih =>
    simpa [Function.iterate_succ_apply, nextTotal, he] using ih

/-- Dropping any initial segment leaves the corresponding shorter exact path. -/
theorem EndsAt.drop {next : S → Option S} {x e : S} {n : ℕ}
    (h : EndsAt next x n e) (i : ℕ) (hi : i ≤ n) :
    EndsAt next ((nextTotal next)^[i] x) (n - i) e := by
  induction i generalizing x n with
  | zero => simpa using h
  | succ i ih =>
    cases h with
    | zero he => omega
    | @succ x y n e he ht =>
      have hii : i ≤ n := by omega
      simpa [Function.iterate_succ_apply, nextTotal, he] using ih ht hii

/-- The physical path follows the visible orbit for every one of its positions. -/
theorem EndsAt.labels {next : S → Option S} (f : V → V) (label : S → V)
    (respects : Respects f label next) {x e : S} {n : ℕ}
    (h : EndsAt next x n e) (i : ℕ) (hi : i ≤ n) :
    label ((nextTotal next)^[i] x) = f^[i] (label x) := by
  induction h generalizing i with
  | zero _ =>
    have : i = 0 := by omega
    simp [this]
  | succ he ht ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hii := Nat.le_of_succ_le_succ hi
      simp only [Function.iterate_succ_apply, nextTotal, he, Option.getD_some]
      rw [ih i hii, respects _ _ he]

abbrev Endpoint (next : S → Option S) := {e : S // next e = none}

/-- Every field is supplied by `path_cover_exists`, using termination and
partial injectivity.  The equivalence is the complete physical-slot cover. -/
structure PathCover (next : S → Option S) where
  length : Endpoint next → ℕ
  positive : ∀ e, 0 < length e
  start : Endpoint next → S
  equiv : (Σ e, Fin (length e)) ≃ S
  equiv_iterate : ∀ e i, equiv ⟨e, i⟩ = (nextTotal next)^[i.val] (start e)
  endsAt : ∀ e, EndsAt next (start e) (length e - 1) e.val

/-- Every finite terminating partial injection decomposes into a disjoint
family of nonempty paths indexed by its actual endpoints. -/
theorem path_cover_exists [Fintype S] (next : S → Option S)
    (hinj : PartialInjective next) (hterm : ∀ s, Terminates next s) :
    Nonempty (PathCover next) := by
  classical
  choose depth final hends using fun s => (hterm s).exists_endsAt
  let fibre (e : Endpoint next) := Finset.univ.filter (fun s => final s = e.val)
  have hfibre (e : Endpoint next) : (fibre e).Nonempty := by
    refine ⟨e.val, ?_⟩
    have h := (hends e.val).unique (EndsAt.zero e.property)
    simp [fibre, h.2]
  choose start hstart hmax using fun e => Finset.exists_max_image (fibre e) depth (hfibre e)
  let last (e : Endpoint next) := depth (start e)
  have hend (e : Endpoint next) : EndsAt next (start e) (last e) e.val := by
    have he := (Finset.mem_filter.mp (hstart e)).2
    simpa [last, he] using hends (start e)
  let pathMap : (Σ e : Endpoint next, Fin (last e + 1)) → S :=
    fun p => (nextTotal next)^[p.2.val] (start p.1)
  have hpath (e : Endpoint next) (i : Fin (last e + 1)) :
      EndsAt next (pathMap ⟨e, i⟩) (last e - i.val) e.val := by
    apply (hend e).drop i.val
    have := i.isLt
    omega
  have path_injective : Function.Injective pathMap := by
    rintro ⟨e, i⟩ ⟨d, j⟩ heq
    have hu := (hpath e i).unique (heq.symm ▸ hpath d j)
    have hed : e = d := Subtype.ext hu.2
    subst d
    have hij : i = j := by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    subst j
    rfl
  have path_surjective : Function.Surjective pathMap := by
    intro s
    let e : Endpoint next := ⟨final s, (hends s).endpoint⟩
    have hs : s ∈ fibre e := by simp [fibre, e]
    have hle : depth s ≤ last e := hmax e s hs
    let i : Fin (last e + 1) := ⟨last e - depth s, by omega⟩
    refine ⟨⟨e, i⟩, ?_⟩
    have hpi : EndsAt next (pathMap ⟨e, i⟩) (depth s) (final s) := by
      have he : last e - (last e - depth s) = depth s := by omega
      simpa [i, e, he] using hpath e i
    exact hpi.source_unique hinj (hends s)
  exact ⟨{
    length := fun e => last e + 1
    positive := fun _ => Nat.succ_pos _
    start := start
    equiv := Equiv.ofBijective pathMap ⟨path_injective, path_surjective⟩
    equiv_iterate := fun _ _ => rfl
    endsAt := fun e => by simpa using hend e
  }⟩

theorem PathCover.labels {next : S → Option S} (cover : PathCover next)
    (f : V → V) (label : S → V) (respects : Respects f label next)
    (e : Endpoint next) (i : Fin (cover.length e)) :
    label (cover.equiv ⟨e, i⟩) = f^[i.val] (label (cover.start e)) := by
  rw [cover.equiv_iterate]
  apply (cover.endsAt e).labels f label respects i.val
  have := i.isLt
  omega

theorem PathCover.end_label {next : S → Option S} (cover : PathCover next)
    (f : V → V) (label : S → V) (respects : Respects f label next)
    (e : Endpoint next) :
    f^[cover.length e - 1] (label (cover.start e)) = label e.val := by
  have hl := (cover.endsAt e).labels f label respects (cover.length e - 1) (le_refl _)
  rw [(cover.endsAt e).iterate] at hl
  exact hl.symm

end OneRing.Circle

#print axioms OneRing.Circle.path_cover_exists
#print axioms OneRing.Circle.PathCover.labels
