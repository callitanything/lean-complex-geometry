module

import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSeparation
import ComplexGeometry.Algebra.Polynomial.PrimeWeights
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm

/-!
# A common set of primes for two analytic equations

Containment of the local zero loci is enough. No decomposition of
the hypersurface into analytic subsets is part of the input.
-/

public section

open Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

theorem dvd_germ_iff_eventually_zero (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hp : Prime (ofAnalyticAt f hf)) :
    ofAnalyticAt f hf ∣ ofAnalyticAt g hg ↔ ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨qfun, hqa, rfl⟩ := exists_rep q
    have heq : g =ᶠ[𝓝 x] fun y ↦ f y * qfun y := by
      apply (ofAnalyticAt_eq_iff (hf := hg) (hg := hf.mul hqa)).mp
      rw [ofAnalyticAt_mul]
      exact hq
    filter_upwards [heq] with y hy hzero
    simp [hy, hzero]
  · intro hz
    by_cases hfx : f x = 0
    · by_contra hnd
      have hrel : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt g hg) :=
        hp.irreducible.isRelPrime_iff_not_dvd.mpr hnd
      have hfreq := frequently_zero_and_ne_zero hf hg hfx hrel
      obtain ⟨y, ⟨hyf, hyg⟩, hy⟩ := (hfreq.and_eventually hz).exists
      exact hyg (hy hyf)
    · have hfunit : IsUnit (ofAnalyticAt f hf) :=
        (AnalyticGerm.isUnit_iff _).mpr (by simpa using hfx)
      exact hfunit.dvd

theorem prime_dvd_germ_of_support (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hs : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) {p : AnalyticGerm ℂ x}
    (hp : Prime p) (hu : p ∣ ofAnalyticAt g hg) : p ∣ ofAnalyticAt f hf := by
  obtain ⟨pfunc, hpa, rfl⟩ := exists_rep p
  apply (dvd_germ_iff_eventually_zero hpa hf hp).mpr
  have hgzero := (dvd_germ_iff_eventually_zero hpa hg hp).mp hu
  filter_upwards [hgzero, hs] with y hy hsy hpzero
  exact hsy (hy hpzero)

/-- Choose analytic representatives of all the local components. -/
theorem exists_germ_prime_weights (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hn : ¬ f =ᶠ[𝓝 x] 0) (hs : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) :
    ∃ (n : ℕ) (s : Fin n → E → ℂ) (ha : ∀ i, AnalyticAt ℂ (s i) x)
        (m a : Fin n → ℕ),
      let p := fun i ↦ ofAnalyticAt (s i) (ha i)
      (∀ i, Prime (p i)) ∧ Pairwise (fun i j ↦ IsRelPrime (p i) (p j)) ∧
      (∀ i, 0 < m i) ∧ Associated (∏ i, p i ^ m i) (ofAnalyticAt f hf) ∧
        Associated (∏ i, p i ^ a i) (ofAnalyticAt g hg) := by
  classical
  have hfne : ofAnalyticAt f hf ≠ 0 := (ofAnalyticAt_ne_zero_iff hf).mpr hn
  have hgne : ofAnalyticAt g hg ≠ 0 := by
    apply (ofAnalyticAt_ne_zero_iff hg).mpr
    intro hgzero
    apply hn
    filter_upwards [hgzero, hs] with y hy hsy
    exact hsy hy
  obtain ⟨n, p, m, a, hp, hpair, hm, hfprod, hgprod⟩ :=
    exists_common_prime_weights hfne hgne (fun q hq hqg ↦ prime_dvd_germ_of_support hf hg hs hq hqg)
  have hreps : ∀ i, ∃ s : E → ℂ, ∃ ha : AnalyticAt ℂ s x, ofAnalyticAt s ha = p i :=
    fun i ↦ exists_rep (p i)
  choose s ha hrep using hreps
  refine ⟨n, s, ha, m, a, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hrep] using hp
  · simpa only [hrep] using hpair
  · exact hm
  · simpa only [hrep] using hfprod
  · simpa only [hrep] using hgprod

end ComplexGeometry
