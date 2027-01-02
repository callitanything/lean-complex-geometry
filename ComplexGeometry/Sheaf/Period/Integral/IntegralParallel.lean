module

import ComplexGeometry.Sheaf.Period.Integral.IntegralLocalClass
public import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafPeriods
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Topology.FiberBundle.Parallel.LocalParallel
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses

/-!
# Integral sections give parallel families of rational cohomology classes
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
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (hF : ∀ b : U, LocallyContractibleSpace ↥(p ⁻¹' {b.val}))

def rationalizedIntegralValue (a : U) :
    integralFirstSections p U →+ RationalCohomology ↥(p ⁻¹' {a.val}) 1 :=
  letI : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  (RationalCohomology.ofIntegralSheaf (hF a) 1).comp
    (integralFirstValue p hp a.val a.property)

set_option backward.isDefEq.respectTransparency false in
theorem rationalizedIntegralValue_parallel (s : integralFirstSections p U) :
    (fun a : U ↦ rationalizedIntegralValue p hp hF a s) ∈ parallelFiberClasses p U 1 := by
  apply mem_parallelFiberClasses_of_locally_restrictToFibers
  intro b
  obtain ⟨V, e, hb, α, hα⟩ := exists_local_integralClass p hp s b
  let : ParacompactSpace ↥(p ⁻¹' (V : Set B)) := paracompact_open (Opens.comap p V)
  let hV : LocallyContractibleSpace ↥(p ⁻¹' (V : Set B)) := locallyContractible_open (Opens.comap p V)
  refine ⟨V, e, hb, RationalCohomology.ofIntegralSheaf hV 1 α, ?_⟩
  intro a
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  change RationalCohomology.pullback (inclusionInTube p a) 1
      (RationalCohomology.ofIntegralSheaf hV 1 α) = _
  rw [← RationalCohomology.ofIntegralSheaf_pullConstant hV (hF ⟨a.val, e a.property⟩), hα]
  rfl

end ComplexGeometry
