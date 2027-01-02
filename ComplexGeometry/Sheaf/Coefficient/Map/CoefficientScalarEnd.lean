module

import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientEnd
import ComplexGeometry.Sheaf.DirectImage.Projection.ScalarProjection
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicAtlas

/-!
# The coefficient morphism is compatible with constant scalars
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open scoped Manifold ContDiff

namespace ComplexGeometry

open DirectImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {B : Type} [TopologicalSpace B] [ChartedSpace F B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (J : InjectiveResolution A)
  (K : InjectiveResolution (under A))

attribute [local instance] push_leftExact push_additive enough ANNS.ChapterII.OrderedCech.has_ext

set_option backward.isDefEq.respectTransparency false in
theorem coefficientSections_scalarEnd {P : Type} [AddCommGroup P]
    (a : GX (TopCat.of X) P ⟶ under A) (D : Opens B)
    (z : S (constantImage (⟨p, hp.continuous⟩ : C(X, B)) P 1).obj D) (c : ℂ) :
    coefficientSections (holomorphicFunctionsMap hp).ringMap J K
        (a ≫ additiveSheafMap (scalarEnd A c)) D z =
      (additiveSheafMap (scalarEnd (((direct (holomorphicFunctionsMap hp).ringMap).rightDerived 1).obj A)
        c)).hom.app (op D) (coefficientSections (holomorphicFunctionsMap hp).ringMap J K a D z) := by
  let u : additiveRow J ⟶ additiveRow J :=
    (SheafOfModules.toSheaf (holomorphicStructureSheaf E X)).mapShortComplex.map
      (scalarRowEnd (Resolution.row J 0) c)
  let f := additiveSheafMap (scalarEnd (((direct (holomorphicFunctionsMap hp).ringMap).rightDerived 1).obj A) c)
  have hf : (BaseMap.push (TopCat.ofHom (⟨p, hp.continuous⟩ : C(X, B)))).map u.τ₃ ≫
      (SheafOfModules.toSheaf (holomorphicStructureSheaf F B)).map
        (moduleProjection (holomorphicFunctionsMap hp).ringMap J) =
      (SheafOfModules.toSheaf (holomorphicStructureSheaf F B)).map
        (moduleProjection (holomorphicFunctionsMap hp).ringMap J) ≫ f := by
    have hh := congrArg (fun k ↦ (SheafOfModules.toSheaf (holomorphicStructureSheaf F B)).map k)
      (scalarEnd_moduleProjection hp J c)
    rw [Functor.map_comp, Functor.map_comp] at hh
    exact hh
  have hh := coefficientSections_end (holomorphicFunctionsMap hp).ringMap J K u f hf a D z
  exact hh

end ComplexGeometry
