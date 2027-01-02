module

import ComplexGeometry.Analysis.Hypersurface.Reduced.GermProducts
public import ComplexGeometry.Algebra.Polynomial.MarkedProduct
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSupport
import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedGerm
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm

/-!
# Reduced local equations for two zero divisors

The two products have the same factors with possibly different exponents.
Nearby the factors remain reduced and relatively prime, even when
irreducibility changes. The indexing set is fixed across the neighborhood.
-/

public section

open Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J]

/-- A simultaneous local factorization at a point in a vector space. -/
structure ReducedEquationsAt (f g : E → ℂ) (s : J → E → ℂ) (m a : J → ℕ) (x : E) : Prop where
  first : AnalyticAt ℂ f x
  second : AnalyticAt ℂ g x
  equations : ∀ i, AnalyticAt ℂ (s i) x
  factors : IsReducedPair (ofAnalyticAt f first) (ofAnalyticAt g second)
    (fun i ↦ ofAnalyticAt (s i) (equations i)) m a

variable [FiniteDimensional ℂ E] {f g : E → ℂ} {x : E}
  {s : J → E → ℂ} {m a : J → ℕ}

theorem ReducedEquationsAt.eventually_of_prime (h : ReducedEquationsAt f g s m a x)
    (hp : ∀ i, Prime (ofAnalyticAt (s i) (h.equations i))) :
    ∀ᶠ y in 𝓝 x, ReducedEquationsAt f g s m a y := by
  classical
  have hsq : ∀ᶠ y in 𝓝 x, ∀ i, ∃ hi : AnalyticAt ℂ (s i) y,
      Squarefree (ofAnalyticAt (s i) hi) :=
    Filter.eventually_all.mpr fun i ↦ eventually_squarefree_of_prime (h.equations i) (hp i)
  have hsep : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j →
      ∃ (hi : AnalyticAt ℂ (s i) y) (hj : AnalyticAt ℂ (s j) y),
        IsRelPrime (ofAnalyticAt (s i) hi) (ofAnalyticAt (s j) hj) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ hn ↦ (hn hij).elim)
    · filter_upwards [eventually_isRelPrime_ofAnalyticAt (h.equations i) (h.equations j)
        (h.factors.separate hij)] with y hy _
      exact hy
  have hfprod := eventually_associated_prod_pow h.first h.equations h.factors.first
  have hgprod := eventually_associated_prod_pow h.second h.equations h.factors.second
  filter_upwards [h.first.eventually_analyticAt, h.second.eventually_analyticAt,
    hsq, hsep, hfprod, hgprod] with y hfy hgy hsqy hsepy hfp hgp
  choose hy hysq using hsqy
  refine ⟨hfy, hgy, hy, ?_⟩
  refine ⟨hfp hfy hy, hgp hgy hy, h.factors.positive, hysq, ?_⟩
  intro i j hij
  obtain ⟨hi, hj, hh⟩ := hsepy i j hij
  exact hh

/-- A single finite list of equations works on a neighborhood of the center. -/
theorem exists_reducedEquationsAt (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hn : ¬ f =ᶠ[𝓝 x] 0) (hs : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) :
    ∃ (n : ℕ) (s : Fin n → E → ℂ) (m a : Fin n → ℕ)
      (h : ReducedEquationsAt f g s m a x),
      (∀ i, Prime (ofAnalyticAt (s i) (h.equations i))) ∧
      ∀ᶠ y in 𝓝 x, ReducedEquationsAt f g s m a y := by
  obtain ⟨n, s, ha, m, a, hp, hpair, hm, hfirst, hsecond⟩ :=
    exists_germ_prime_weights hf hg hn hs
  have hred : ReducedEquationsAt f g s m a x :=
    ⟨hf, hg, ha, ⟨hfirst, hsecond, hm, fun i ↦ (hp i).squarefree, hpair⟩⟩
  exact ⟨n, s, m, a, hred, hp, hred.eventually_of_prime hp⟩

end ComplexGeometry
