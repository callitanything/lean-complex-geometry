module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import ComplexGeometry.Fibration.Tube.Detection.ConstantRegular
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductConstantSurjection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A local integral section is determined freely by one value in a product chart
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
attribute [local instance] paracompact_open

include h

set_option backward.isDefEq.respectTransparency false in
theorem bijective_integralFirstValue [PreconnectedSpace ↥U] {F : Type} [TopologicalSpace F]
    (t : FiberProductChart p (U : Set B) F) (a : U) :
    Function.Bijective (integralFirstValue p hp a.val a.property) := by
  let J := injectiveResolution (GX (TopCat.of X) ℤ)
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  constructor
  · exact injective_constantValue p J hp h a
  · intro z
    obtain ⟨w, hw⟩ := t.surjective_pullConstant_inclusionInTube p ℤ a 1 z
    refine ⟨constantTubeEdge p J U w, ?_⟩
    change constantValue p J hp a.val a.property (constantTubeEdge p J U w) = z
    exact (constantValue_constantTubeEdge p J U hp a.val a.property w).trans hw

theorem exists_bijective_integralFirstValue (b : B) (hb : b ∈ U) :
    ∃ V : Opens B, V ≤ U ∧ b ∈ V ∧
      ∀ a : V, Function.Bijective (integralFirstValue p hp a.val a.property) := by
  obtain ⟨V, hVU, hbV, hV, ⟨t⟩⟩ := h (le_refl U) ⟨b, hb⟩
  let : ContractibleSpace ↥V := hV
  refine ⟨V, hVU, hbV, ?_⟩
  intro a
  exact bijective_integralFirstValue p hp (h.mono hVU) t a

end ComplexGeometry
