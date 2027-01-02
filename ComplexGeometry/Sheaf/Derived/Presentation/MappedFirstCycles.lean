module

public import ComplexGeometry.Sheaf.Open.Restriction.ResolutionComparison
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstPresentation

/-!
# Writing the first projection via the cycles of the mapped complex
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category C] [Abelian C]
  {F F' : C} (I : InjectiveResolution F) (J : InjectiveResolution F') (a : F ⟶ F')

variable {D : Type*} [Category D] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  [HasInjectiveResolutions C]

def mappedFirstCycles :
    G.obj (firstCycles J) ⟶ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).cycles 1 :=
  firstCyclesMap J G ≫
    (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).cyclesIsoSc' 0 1 2 (by simp) (by simp)).inv

omit [PreservesFiniteLimits G] [HasInjectiveResolutions C] in
theorem mappedFirstCycles_i :
    mappedFirstCycles J G ≫ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).iCycles 1 =
      G.map (J.cocomplex.sc' 0 1 2).iCycles := by
  simp only [mappedFirstCycles, Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    firstCyclesMap, ShortComplex.liftCycles_i]

omit [PreservesFiniteLimits G] [HasInjectiveResolutions C] in
theorem mappedFirstCycles_natural :
    G.map (resolutionComparison I J a).τ₃ ≫ mappedFirstCycles J G =
      mappedFirstCycles I G ≫ HomologicalComplex.cyclesMap
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map (InjectiveResolution.desc a J I)) 1 := by
  apply (cancel_mono (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).iCycles 1)).1
  rw [Category.assoc, mappedFirstCycles_i, Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, mappedFirstCycles_i, ← G.map_comp, resolutionComparison_iCycles, G.map_comp]
  rfl

omit [PreservesFiniteLimits G] in
theorem firstProjection_eq :
    firstProjection J G =
      mappedFirstCycles J G ≫ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).homologyπ 1 ≫
        (J.isoRightDerivedObj G 1).inv := by
  dsimp only [firstProjection, firstIso, firstComplex, mappedFirstCycles, Iso.trans_inv]
  simp only [Category.assoc, HomologicalComplex.π_homologyIsoSc'_inv_assoc]

end DirectImage

end ComplexGeometry
