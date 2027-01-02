module

import ComplexGeometry.Sheaf.Period.Integral.IntegralFiberEquiv
import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveIntegralSection
import ComplexGeometry.Fibration.Tube.Detection.ConstantRegular
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis

/-!
# A single fiber of rank two suffices to divide an integral section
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

theorem exists_primitive_integral_section_of_fiber [PreconnectedSpace ↥U]
    (a : U) (ha : Nonempty (fiberCohomology p a.val ℤ ≃+ (ℤ × ℤ)))
    {z : integralFirstSections p U} (hz : z ≠ 0) :
    ∃ (n : ℕ) (_ : 0 < n) (s : integralFirstSections p U),
      n • s = z ∧ IsPrimitiveIntegralSection p hp s := by
  classical
  let : Nonempty ↥U := ⟨a⟩
  let : ConnectedSpace ↥U := ConnectedSpace.mk (toPreconnectedSpace := inferInstance) ⟨a⟩
  have hG (b : U) : Nonempty (fiberCohomology p b.val ℤ ≃+ (ℤ × ℤ)) :=
    ⟨(Classical.choice (nonempty_integralFirstEquiv p hp h a b)).symm.trans (Classical.choice ha)⟩
  let J := injectiveResolution (GX (TopCat.of X) ℤ)
  have hnonzero (b : U) : integralFirstValue p hp b.val b.property z ≠ 0 := by
    intro he
    apply hz
    apply (injective_constantValue p J hp h b)
    simpa only [map_zero] using he
  exact exists_primitive_integral_section p hp h z hG hnonzero

end ComplexGeometry
