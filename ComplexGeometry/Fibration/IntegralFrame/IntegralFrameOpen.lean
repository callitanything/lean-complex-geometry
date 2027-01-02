module

public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Fibration.Tube.Detection.ConstantRegular

/-!
# Integral coordinates on a connected regular open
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
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B} (h : HasProductBasis p U)

attribute [local instance] push_leftExact push_additive enough has_ext

include h

theorem IsIntegralFrame.basis_pair [ConnectedSpace ↥U]
    {s t : integralFirstSections p U} (hst : IsIntegralFrame p hp s t) :
    IsIntegerBasisPair s t := by
  let a : U := Classical.choice inferInstance
  let ev := integralFirstValue p hp a.val a.property
  have hi : Function.Injective ev :=
    injective_constantValue p (injectiveResolution (GX (TopCat.of X) ℤ)) hp h a
  constructor
  · intro c d hcd
    apply (hst a).injective
    simpa only [map_add, map_zsmul] using congrArg ev hcd
  · intro x
    obtain ⟨c, hc⟩ := (hst a).surjective (ev x)
    refine ⟨c, hi ?_⟩
    simpa only [map_add, map_zsmul] using hc

theorem IsIntegralFrame.basis_pair_restrict {s t : integralFirstSections p U}
    (hst : IsIntegralFrame p hp s t) (e : V ≤ U) [ConnectedSpace ↥V] :
    IsIntegerBasisPair (integralFirstRestrict p e s) (integralFirstRestrict p e t) := by
  exact (hst.restrict p hp e).basis_pair p hp (h.mono e)

end ComplexGeometry
