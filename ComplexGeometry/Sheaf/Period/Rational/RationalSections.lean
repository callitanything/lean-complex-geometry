module

import ComplexGeometry.Sheaf.Period.Rational.RationalGluing
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelRestriction
public import ComplexGeometry.Sheaf.Period.Rational.RationalParallel
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis

/-!
# Sections of the first rational direct image on an arbitrary open set
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

/-- Sections of the actual derived sheaf, before imposing any local product
hypothesis. -/
abbrev rationalFirstSections (U : Opens B) :=
  ↥(S (constantImage p ℚ 1).obj U)

abbrev rationalFirstRestrict (e : V ≤ U) :
    rationalFirstSections p U →+ rationalFirstSections p V :=
  res (constantImage p ℚ 1).obj e

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]

/-- Restriction to the fibers via the standard injective resolution. -/
abbrev rationalFirstValues (U : Opens B) :
    rationalFirstSections p U →+ parallelFiberClasses p U 1 :=
  rationalFiberValues p (injectiveResolution (GX (TopCat.of X) ℚ)) U

theorem rationalFirstValues_restrict (e : V ≤ U) (s : rationalFirstSections p U) :
    rationalFirstValues p V (rationalFirstRestrict p e s) =
      restrictParallel p e 1 (rationalFirstValues p U s) := by
  apply Subtype.ext
  funext a
  exact rationalValue_res p (injectiveResolution (GX (TopCat.of X) ℚ)) s e a

theorem bijective_rationalFirstValues (h : HasProductBasis p U) :
    Function.Bijective (rationalFirstValues p U) := by
  exact (rationalFiberEquiv p (injectiveResolution (GX (TopCat.of X) ℚ)) h).bijective

theorem bijective_rationalFirstRestrict (h : HasProductBasis p U) (e : V ≤ U)
    (he : Function.Bijective (restrictParallel p e 1)) :
    Function.Bijective (rationalFirstRestrict p e) := by
  have hu := bijective_rationalFirstValues p h
  have hv := bijective_rationalFirstValues p (h.mono e)
  constructor
  · intro s t hs
    apply hu.1
    apply he.1
    rw [← rationalFirstValues_restrict p e s, ← rationalFirstValues_restrict p e t, hs]
  · intro t
    obtain ⟨c, hc⟩ := he.2 (rationalFirstValues p V t)
    obtain ⟨s, hs⟩ := hu.2 c
    refine ⟨s, hv.1 ?_⟩
    rw [rationalFirstValues_restrict, hs, hc]

end ComplexGeometry
