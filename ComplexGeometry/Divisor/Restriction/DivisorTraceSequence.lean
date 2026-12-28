module

public import ComplexGeometry.Divisor.Structure.DivisorFunctions
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstComparison

/-!
# The divisor sequence on the inverse image
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open Set

namespace ComplexGeometry

namespace LineCocycle

open DirectImage

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) (Z : Set M)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

set_option backward.isDefEq.respectTransparency false in
theorem adjoint_divisorRestrictionMap :
    BaseMap.adjoint (Trace.incl (X := TopCat.of M) Z) (divisorRestrictionMap s Z) =
      (BaseMap.inv (Trace.incl (X := TopCat.of M) Z)).map (divisorQuotient s) := by
  apply ((BaseMap.adj (Trace.incl (X := TopCat.of M) Z)).homEquiv _ _).injective
  simp only [BaseMap.adjoint, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  have hn := (BaseMap.adj (Trace.incl (X := TopCat.of M) Z)).unit.naturality (divisorQuotient s)
  simp only [Functor.id_map, Functor.comp_map] at hn
  change divisorQuotient s ≫ BaseMap.unit (Trace.incl (X := TopCat.of M) Z)
      (additiveSheaf (divisorStructureModule s)) =
    BaseMap.unit (Trace.incl (X := TopCat.of M) Z) (holomorphicAdditiveSheaf E M) ≫
      (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).map
        ((BaseMap.inv (Trace.incl (X := TopCat.of M) Z)).map (divisorQuotient s))
  exact hn

set_option backward.isDefEq.respectTransparency false in
theorem shortExact_divisorTrace (hd : Dense {x | s.val x ≠ 0}) :
    ∃ hz : (BaseMap.inv (Trace.incl (X := TopCat.of M) Z)).map
        (additiveSheafMap (contractSection s (trivial E M)).moduleMap) ≫
      (BaseMap.inv (Trace.incl (X := TopCat.of M) Z)).map (additiveSheafMap (divisorProjection s (trivial E M))) = 0,
      (ShortComplex.mk _ _ hz).ShortExact := by
  let T := (divisorSequence s (trivial E M)).map
    (SheafOfModules.toSheaf (holomorphicStructureSheaf E M))
  have hT : T.ShortExact := under_exact (shortExact_divisorSequence (trivial E M) hd)
  let F := BaseMap.inv (Trace.incl (X := TopCat.of M) Z)
  let : F.Additive := BaseMap.additive _
  let : CategoryTheory.Limits.PreservesFiniteLimits F := BaseMap.left _
  let : CategoryTheory.Limits.PreservesFiniteColimits F := BaseMap.right _
  let : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive F
  have h := hT.map_of_exact F
  exact ⟨(T.map F).zero, h⟩

end LineCocycle

end ComplexGeometry
