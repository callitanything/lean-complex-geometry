module

public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
public import ComplexGeometry.Topology.FibreBundle.LocalProduct.ProductConstant

/-!
# Restrictions of integral classes on tubes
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

/-- The inclusion of the preimages of two nested open subsets of the base. -/
abbrev smallerTubeInclusion (i : V ≤ U) :
    C(↥(Opens.comap p V), ↥(Opens.comap p U)) :=
  ContinuousMap.inclusion
    (show (Opens.comap p V : Set X) ⊆ (Opens.comap p U : Set X) from fun _ hx ↦ i hx)

abbrev integralTubeRestrict (i : V ≤ U) :
    integralTubeClasses p U →+ integralTubeClasses p V :=
  BaseMap.pullConstant (TopCat.ofHom (smallerTubeInclusion p i)) ℤ 1

variable [T2Space X] [ParacompactSpace ↥(Opens.comap p U)]

theorem pullConstant_integralTubeRestrict (i : V ≤ U) (b : V) (x : integralTubeClasses p U) :
    BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p b)) ℤ 1 (integralTubeRestrict p i x) =
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (⟨b.val, i b.property⟩ : U))) ℤ 1 x := by
  have h := pullConstant_comp ℤ (smallerTubeInclusion p i) (inclusionInTube p b) x
  change BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p
    (⟨b.val, i b.property⟩ : U))) ℤ 1 x = _ at h
  exact h.symm

variable (hp : IsProperMap p) [ParacompactSpace ↥(Opens.comap p V)]

include hp in
theorem integralTubeEdge_integralTubeRestrict (i : V ≤ U) (x : integralTubeClasses p U) :
    integralTubeEdge p V (integralTubeRestrict p i x) =
      integralFirstRestrict p i (integralTubeEdge p U x) := by
  apply integralFirstValue_ext p hp
  intro b hb
  rw [integralFirstValue_restrict]
  calc
    _ = BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (⟨b, hb⟩ : V))) ℤ 1
        (integralTubeRestrict p i x) :=
      integralFirstValue_integralTubeEdge p hp V ⟨b, hb⟩ _
    _ = BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (⟨b, i hb⟩ : U))) ℤ 1 x :=
      pullConstant_integralTubeRestrict p i ⟨b, hb⟩ x
    _ = _ := (integralFirstValue_integralTubeEdge p hp U ⟨b, i hb⟩ x).symm

end ComplexGeometry
