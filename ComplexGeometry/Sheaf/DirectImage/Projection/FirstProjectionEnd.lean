module

import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotientCongr
import ComplexGeometry.Sheaf.DirectImage.Projection.FirstProjectionNatural
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstPresentation

/-!
# An endomorphism of a short exact row acts naturally on the derived quotient
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {T : ShortComplex C} [HasInjectiveResolutions C]
  {F : C} (K : InjectiveResolution F) (u : T ⟶ firstSyzygyRow K)

set_option backward.isDefEq.respectTransparency false in
theorem firstProjection_postcompose (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H]
    (hT : T.ShortExact) (w : T ⟶ T) (f : F ⟶ F) (h : w.τ₁ ≫ u.τ₁ = u.τ₁ ≫ f) :
    H.map w.τ₃ ≫ H.map u.τ₃ ≫ firstProjection K H =
      H.map u.τ₃ ≫ firstProjection K H ≫ (H.rightDerived 1).map f := by
  have hc := (FirstQuotient.derived K H).comp_eq_of_left_eq hT
    (w ≫ u) (u ≫ resolutionComparison K K f) (by change w.τ₁ ≫ u.τ₁ = u.τ₁ ≫ f; exact h)
  change H.map (w ≫ u).τ₃ ≫ firstProjection K H =
    H.map (u ≫ resolutionComparison K K f).τ₃ ≫ firstProjection K H at hc
  simp only [ShortComplex.comp_τ₃, Functor.map_comp] at hc
  simpa only [Category.assoc, firstProjection_natural K K f H] using hc

end DirectImage

end ComplexGeometry
