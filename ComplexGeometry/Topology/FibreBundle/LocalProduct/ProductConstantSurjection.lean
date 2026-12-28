module

public import ComplexGeometry.Topology.FibreBundle.LocalProduct.ProductConstant

/-!
# Surjectivity of restriction to a fibre in a product neighbourhood
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  (p : C(X, B)) {U : Opens B} (P : Type) [AddCommGroup P]

theorem FibreProductChart.surjective_pullConstant_inclusionInTube
    [T2Space X] (t : FibreProductChart p (U : Set B) F) (a : U)
    [ParacompactSpace ↥(p ⁻¹' {a.val})] (n : ℕ) :
    Function.Surjective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p a)) P n) := by
  let s := t.normalized a.property
  have hslice : s.slice a = inclusionInTube p a := by
    ext x
    exact t.isNormalized_normalized a.property x
  have hleft : s.coord.comp (inclusionInTube p a) = ContinuousMap.id _ := by
    rw [← hslice]
    ext x
    exact congrArg Subtype.val (s.coord_slice a x)
  intro z
  refine ⟨BaseMap.pullConstant (TopCat.ofHom s.coord) P n z, ?_⟩
  have hh := pullConstant_comp P s.coord (inclusionInTube p a) z
  rw [hleft] at hh
  exact hh.symm.trans (pullConstant_id P z)

end ComplexGeometry
