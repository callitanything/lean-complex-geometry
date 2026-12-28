module

public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction

/-!
# Restriction to the support kills the image of the divisor ideal
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) (Z : Set M)

/-- The quotient from holomorphic functions on the ambient manifold. -/
abbrev divisorQuotient :
    holomorphicAdditiveSheaf E M ⟶ additiveSheaf (divisorStructureModule s) :=
  additiveSheafMap (trivialModuleIso E M).inv ≫
    additiveSheafMap (divisorProjection s (trivial E M))

/-- Read a section of the trivial line as a function on a subset. -/
abbrev trivialRestriction :
    additiveSheaf (trivial E M).moduleSheaf ⟶
      ((BaseMap.push (Trace.incl (X := TopCat.of M) Z)).obj (holomorphicRestrictions E Z).sheaf) :=
  additiveSheafMap (trivialModuleIso E M).hom ≫ (locallyExtends_inclusion E Z).restrictionMap

set_option backward.isDefEq.respectTransparency false in
theorem contractSection_comp_trivialRestriction (hz : ∀ x ∈ Z, s.val x = 0) :
    additiveSheafMap (contractSection s (trivial E M)).moduleMap ≫
      trivialRestriction (E := E) Z = 0 := by
  ext U t
  apply Subtype.ext
  funext x
  change (show HolomorphicFunction E U.unop from (trivialModuleIso E M).hom.val.app U
    ((contractSection s (trivial E M)).mapOn U.unop t)).val ⟨x.val.val, x.property⟩ = 0
  rw [trivialModuleIso_hom_apply, Hom.mapOn_apply, contractSection_apply, hz x.val.val x.val.property]
  exact zero_mul _

end LineCocycle

end ComplexGeometry
