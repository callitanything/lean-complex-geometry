module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralParallel
import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelSubtube
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelRestriction

/-!
# Extension over a larger tube with prescribed values of an integral section
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (hF : ∀ b : U, LocallyContractibleSpace ↥(p ⁻¹' {b.val}))

variable {W : Opens B} (i : W ≤ U) (j : W ≤ V) [PathConnectedSpace W]
  (h : HasLocalProducts (p.restrictPreimage W)) (a : W)

include h in
theorem existsUnique_rationalClass_of_integralSection
    (hs : Function.Bijective (RationalCohomology.pullback
      (inclusionInTube p (U := V) ⟨a.val, j a.property⟩) 1))
    (s : integralFirstSections p U) :
    ∃! α : RationalCohomology ↥(p ⁻¹' (V : Set B)) 1, ∀ b : W,
      RationalCohomology.pullback (inclusionInTube p (U := V) ⟨b.val, j b.property⟩) 1 α =
        rationalizedIntegralValue p hp hF ⟨b.val, i b.property⟩ s := by
  let c : parallelFiberClasses p U 1 :=
    ⟨fun b ↦ rationalizedIntegralValue p hp hF b s, rationalizedIntegralValue_parallel p hp hF s⟩
  exact existsUnique_restriction_of_bijective_pullback j h a hs (restrictParallel p i 1 c)

end ComplexGeometry
