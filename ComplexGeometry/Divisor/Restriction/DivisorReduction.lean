module

public import ComplexGeometry.Divisor.Restriction.DivisorQuotientMap
public import Oka.ModuleFlasque

/-!
# Restriction from a divisor with multiplicities to its support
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

set_option backward.isDefEq.respectTransparency false

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) (Z : Set M)

variable (hd : Dense {x | s.val x ≠ 0}) (hz : ∀ x ∈ Z, s.val x = 0)

include hd hz in
theorem exists_divisorReduction :
    ∃ r : additiveSheaf (divisorStructureModule s) ⟶
        ((BaseMap.push (Trace.incl (X := TopCat.of M) Z)).obj (holomorphicRestrictions E Z).sheaf),
      additiveSheafMap (divisorProjection s (trivial E M)) ≫ r = trivialRestriction (E := E) Z := by
  let T := (divisorSequence s (trivial E M)).map
    (SheafOfModules.toSheaf (holomorphicStructureSheaf E M))
  have hT : T.ShortExact := Oka.Grauert.under_exact (shortExact_divisorSequence (trivial E M) hd)
  let : Epi T.g := hT.epi_g
  have hzero : T.f ≫ trivialRestriction (E := E) Z = 0 :=
    contractSection_comp_trivialRestriction s Z hz
  exact ⟨hT.exact.desc (trivialRestriction (E := E) Z) hzero,
    hT.exact.g_desc (trivialRestriction (E := E) Z) hzero⟩

/-- Restriction to locally extendible functions on a subset of the divisor. -/
def divisorReduction :
    additiveSheaf (divisorStructureModule s) ⟶
      ((BaseMap.push (Trace.incl (X := TopCat.of M) Z)).obj (holomorphicRestrictions E Z).sheaf) :=
  (exists_divisorReduction s Z hd hz).choose

theorem divisorProjection_comp_divisorReduction :
    additiveSheafMap (divisorProjection s (trivial E M)) ≫ divisorReduction s Z hd hz =
      trivialRestriction (E := E) Z := by
  exact (exists_divisorReduction s Z hd hz).choose_spec

theorem divisorQuotient_comp_divisorReduction :
    divisorQuotient s ≫ divisorReduction s Z hd hz = (locallyExtends_inclusion E Z).restrictionMap := by
  change additiveSheafMap (trivialModuleIso E M).inv ≫
      (additiveSheafMap (divisorProjection s (trivial E M)) ≫ divisorReduction s Z hd hz) = _
  rw [divisorProjection_comp_divisorReduction]
  change additiveSheafMap (trivialModuleIso E M).inv ≫
      (additiveSheafMap (trivialModuleIso E M).hom ≫
        (locallyExtends_inclusion E Z).restrictionMap) = _
  rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    (SheafOfModules.toSheaf (holomorphicStructureSheaf E M)).map_id, Category.id_comp]

end LineCocycle

end ComplexGeometry
