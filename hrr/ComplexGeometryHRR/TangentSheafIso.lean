module

public import ANNS.ChapterII.InternalHomDualMap
public import ComplexGeometry.Sheaf.Comparison.ANNS.HomBaseChange
public import ComplexGeometry.Sheaf.HolomorphicDeRham.TangentSheaf
public import ComplexGeometryHRR.CotangentHRR
public import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
public import ComplexGeometry.Sheaf.Comparison.ANNS.TensorBaseChange
public import ComplexGeometryHRR.TensorPresentation

public section

/-!
# The tangent sheaf and the holomorphic tangent bundle

The tangent sheaf is the dual of the sheaf of one-forms. In the coordinates `e` it is the sheaf
of sections of the holomorphic tangent bundle whose Chern classes occur in Riemann–Roch.
-/

noncomputable section
namespace IndexInterop

open CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison
open scoped ContDiff Manifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The tangent sheaf is the sheaf of sections of the holomorphic tangent bundle: dualize the
isomorphism of the cotangent sheaves and identify the bundle with its double dual. -/
@[expose] def tangentSheafIso :
    changeBase E X e (tangentSheaf E X) ≅ (Tangent.bundle (pure E X e)).data.sheaf :=
  (baseChangeDualIso E X e (HolomorphicDeRham.cotangent E X)).symm ≪≫
    ((InternalHom.dualFunctor (InternalHom.space (coordinateAtlas E X e).functions)).mapIso
      (cotangentSheafIso E X e).op).symm ≪≫
    (Dual.reverse (Tangent.bundle (pure E X e)).data).iso.symm

variable {ι : Type*} (L : LineCocycle E X ι)

/-- The tensor product of the holomorphic tangent bundle with a line bundle. -/
abbrev twistedTangentBundle : HolBundle.Object (coordinateAtlas E X e) (n * 1) :=
  Tensor.bundle (Tangent.bundle (pure E X e)).data (bundle E X e L).data

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The sheaf `T_X ⊗ L` is the sheaf of sections of the tensor product of the bundles. -/
@[expose] def twistedTangentIso :
    changeBase E X e (moduleTensor (tangentSheaf E X) L.moduleSheaf) ≅
      (twistedTangentBundle E X e L).data.sheaf :=
  (baseChangeTensorIso E X e (tangentSheaf E X) L.moduleSheaf).symm ≪≫
    (RankDescent.tensorSecond (X := InternalHom.space (coordinateAtlas E X e).functions)
      (changeBase E X e (tangentSheaf E X))).mapIso (bundleIso E X e L) ≪≫
    (Modules.tensor (X := InternalHom.space (coordinateAtlas E X e).functions)
      (bundle E X e L).sheaf).mapIso (tangentSheafIso E X e) ≪≫
    Tensor.iso (Tangent.bundle (pure E X e)).data (bundle E X e L).data

end IndexInterop
