import OneRing.Certificate
import OneRing.ForcedEndpoint

/-!
# Correspondence between nonnegative integer, natural and real certificates

These casts connect the physical natural-count construction to the signed
integer network proof. No nonnegativity or endpoint condition is discarded.
-/

namespace OneRing

open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

theorem push_natCast {R : Type*} [Semiring R] (f : V → V) (x : V → ℕ) (y : V) :
    push f (fun v => (x v : R)) y = ((push f x y : ℕ) : R) := by
  simp [push]

theorem orbitSum_natCast {R : Type*} [Semiring R] (f : V → V) (T : ℕ)
    (x : V → ℕ) (y : V) :
    orbitSum f T (fun v => (x v : R)) y = ((orbitSum f T x y : ℕ) : R) := by
  simp only [orbitSum, push_natCast, Nat.cast_sum]

theorem coreCertificate_nat_int (f : V → V) (T : ℕ) (a m g h : V → ℕ) :
    CoreCertificate f T (fun v => (a v : ℤ)) (fun v => (m v : ℤ))
      (fun v => (g v : ℤ)) (fun v => (h v : ℤ)) ↔ CoreCertificate f T a m g h := by
  simp only [CoreCertificate, push_natCast, orbitSum_natCast]
  norm_cast

theorem coreCertificate_nat_real (f : V → V) (T : ℕ) (a m g h : V → ℕ) :
    CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ))
      (fun v => (g v : ℝ)) (fun v => (h v : ℝ)) ↔ CoreCertificate f T a m g h := by
  simp only [CoreCertificate, push_natCast, orbitSum_natCast]
  norm_cast

/-- Every nonnegative integer certificate gives the corresponding natural
count certificate, with equality of all cast coordinates. -/
theorem coreCertificate_toNat (f : V → V) (T : ℕ) (a m : V → ℕ)
    (g h : V → ℤ)
    (hc : CoreCertificate f T (fun v => (a v : ℤ)) (fun v => (m v : ℤ)) g h) :
    CoreCertificate f T a m (fun v => (g v).toNat) (fun v => (h v).toNat) := by
  have hg : ∀ v, ((g v).toNat : ℤ) = g v := fun v => Int.toNat_of_nonneg (hc.1 v)
  have hh : ∀ v, ((h v).toNat : ℤ) = h v := fun v => Int.toNat_of_nonneg (hc.2.1 v)
  apply (coreCertificate_nat_int f T a m _ _).mp
  simpa only [hg, hh] using hc

/-- Real feasibility is exactly natural-count feasibility for a component. -/
theorem unforced_real_iff_natural [Nonempty V]
    (f : V → V) (connected : ∀ v w, Kernel.SameComponent f v w)
    (T : ℕ) (a m : V → ℕ) :
    (∃ g h : V → ℝ, CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h) ↔
      ∃ g h : V → ℕ, CoreCertificate f T a m g h := by
  constructor
  · rintro ⟨g, h, hc⟩
    have hc' : CoreCertificate f T (Box.realVector (fun v => (a v : ℤ)))
        (Box.realVector (fun v => (m v : ℤ))) g h := by
      simpa [Box.realVector] using hc
    obtain ⟨gi, hi, hci⟩ := (ForcedEndpoint.unforced_real_iff_integer f connected T
      (fun v => (a v : ℤ)) (fun v => (m v : ℤ))).mp ⟨g, h, hc'⟩
    exact ⟨fun v => (gi v).toNat, fun v => (hi v).toNat,
      coreCertificate_toNat f T a m gi hi hci⟩
  · rintro ⟨g, h, hc⟩
    exact ⟨fun v => (g v : ℝ), fun v => (h v : ℝ),
      (coreCertificate_nat_real f T a m g h).mpr hc⟩

/-- The exact forced endpoint test with the same natural counts used to
construct physical positions. This is Theorem 4.2(b)'s feasibility equivalence. -/
theorem forced_real_iff_natural [Nonempty V]
    (f : V → V) (connected : ∀ v w, Kernel.SameComponent f v w)
    (T : ℕ) (a m : V → ℕ) (y : V) :
    (∃ g h : V → ℝ, CoreCertificate f T (fun v => (a v : ℝ)) (fun v => (m v : ℝ)) g h ∧
      1 ≤ h y) ↔
      ∃ g h : V → ℕ, CoreCertificate f T a m g h ∧ 1 ≤ h y := by
  constructor
  · rintro ⟨g, h, hc, hy⟩
    have hc' : CoreCertificate f T (Box.realVector (fun v => (a v : ℤ)))
        (Box.realVector (fun v => (m v : ℤ))) g h := by
      simpa [Box.realVector] using hc
    obtain ⟨gi, hi, hci, hiy⟩ := (ForcedEndpoint.forced_real_iff_integer f connected T
      (fun v => (a v : ℤ)) (fun v => (m v : ℤ)) y).mp ⟨g, h, hc', hy⟩
    refine ⟨fun v => (gi v).toNat, fun v => (hi v).toNat,
      coreCertificate_toNat f T a m gi hi hci, ?_⟩
    change 1 ≤ (hi y).toNat
    omega
  · rintro ⟨g, h, hc, hy⟩
    refine ⟨fun v => (g v : ℝ), fun v => (h v : ℝ),
      (coreCertificate_nat_real f T a m g h).mpr hc, ?_⟩
    change (1 : ℝ) ≤ (h y : ℝ)
    exact_mod_cast hy

#print axioms coreCertificate_toNat
#print axioms unforced_real_iff_natural
#print axioms forced_real_iff_natural

end OneRing
