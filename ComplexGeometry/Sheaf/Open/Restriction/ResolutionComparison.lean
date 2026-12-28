module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstPresentation

/-!
# The morphism of first syzygy rows induced by comparison of injective resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C : Type*} [Category C] [Abelian C]
  {F F' : C} (I : InjectiveResolution F) (J : InjectiveResolution F') (a : F ⟶ F')

def comparisonCycles : firstCycles I ⟶ firstCycles J :=
  (J.cocomplex.sc' 0 1 2).liftCycles
    ((I.cocomplex.sc' 0 1 2).iCycles ≫ (InjectiveResolution.desc a J I).f 1) (by
      change ((I.cocomplex.sc' 0 1 2).iCycles ≫ (InjectiveResolution.desc a J I).f 1) ≫
        J.cocomplex.d 1 2 = 0
      rw [Category.assoc, (InjectiveResolution.desc a J I).comm 1 2, ← Category.assoc]
      change ((I.cocomplex.sc' 0 1 2).iCycles ≫ (I.cocomplex.sc' 0 1 2).g) ≫ _ = 0
      rw [ShortComplex.iCycles_g, zero_comp]
    )

def resolutionComparison : firstSyzygyRow I ⟶ firstSyzygyRow J where
  τ₁ := a
  τ₂ := (InjectiveResolution.desc a J I).f 0
  τ₃ := comparisonCycles I J a
  comm₁₂ := by
    exact (InjectiveResolution.desc_commutes_zero a J I).symm
  comm₂₃ := by
    apply (cancel_mono (J.cocomplex.sc' 0 1 2).iCycles).1
    change ((InjectiveResolution.desc a J I).f 0 ≫ toFirstCycles J) ≫
      (J.cocomplex.sc' 0 1 2).iCycles =
      (toFirstCycles I ≫ comparisonCycles I J a) ≫ (J.cocomplex.sc' 0 1 2).iCycles
    rw [Category.assoc, Category.assoc, comparisonCycles, ShortComplex.liftCycles_i]
    rw [ShortComplex.toCycles_i]
    rw [← Category.assoc (toFirstCycles I), ShortComplex.toCycles_i]
    exact (InjectiveResolution.desc a J I).comm 0 1

theorem resolutionComparison_iCycles :
    (resolutionComparison I J a).τ₃ ≫ (J.cocomplex.sc' 0 1 2).iCycles =
      (I.cocomplex.sc' 0 1 2).iCycles ≫ (InjectiveResolution.desc a J I).f 1 := by
  exact ShortComplex.liftCycles_i _ _ _

end DirectImage

end ComplexGeometry
