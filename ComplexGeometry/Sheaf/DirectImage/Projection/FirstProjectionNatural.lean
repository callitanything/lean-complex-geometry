module

import ComplexGeometry.Sheaf.Derived.Presentation.MappedFirstCycles
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotient
public import ComplexGeometry.Sheaf.Open.Restriction.ResolutionComparison

/-!
# Naturality of the degree-one projection to a derived functor
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C : Type*} [Category C] [Abelian C]
  {F F' : C} (I : InjectiveResolution F) (J : InjectiveResolution F') (a : F ⟶ F')

variable {D : Type*} [Category D] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  [HasInjectiveResolutions C]

set_option backward.isDefEq.respectTransparency false

omit [PreservesFiniteLimits G] in
theorem firstProjection_natural :
    firstProjection I G ≫ (G.rightDerived 1).map a =
      G.map (resolutionComparison I J a).τ₃ ≫ firstProjection J G := by
  rw [firstProjection_eq I G, firstProjection_eq J G]
  have h := InjectiveResolution.isoRightDerivedObj_inv_naturality a I J
    (InjectiveResolution.desc a J I) (InjectiveResolution.desc_commutes_zero a J I) G 1
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h
  simp only [Category.assoc, h, HomologicalComplex.homologyπ_naturality_assoc]
  rw [← Category.assoc, ← mappedFirstCycles_natural I J a G]
  simp only [Category.assoc]

theorem firstQuotient_map_derived :
    FirstQuotient.map (FirstQuotient.derived I G) (FirstQuotient.derived J G)
        (resolutionComparison I J a) = (G.rightDerived 1).map a := by
  let : Epi (firstProjection I G) := firstProjection_epi I G
  apply (cancel_epi (firstProjection I G)).1
  change (FirstQuotient.derived I G).π ≫ _ = _
  rw [FirstQuotient.π_map]
  exact (firstProjection_natural I J a G).symm

end DirectImage

end ComplexGeometry
