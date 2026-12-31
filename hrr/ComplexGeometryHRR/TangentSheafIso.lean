module

public import ANNS.ChapterII.InternalHomDualMap
public import ComplexGeometry.Sheaf.Comparison.ANNS.HomBaseChange
public import ComplexGeometry.Sheaf.HolomorphicDeRham.TangentSheaf
public import ComplexGeometryHRR.CotangentHRR

@[expose] public section

/-!
# The tangent sheaf and the holomorphic tangent bundle

The tangent sheaf is the dual of the sheaf of one-forms. In the coordinates `e` it is the sheaf
of sections of the holomorphic tangent bundle whose Chern classes occur in Riemann–Roch.
-/

noncomputable section
namespace IndexInterop

open CategoryTheory
open ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison
open scoped ContDiff Manifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The tangent sheaf is the sheaf of sections of the holomorphic tangent bundle: dualize the
isomorphism of the cotangent sheaves and identify the bundle with its double dual. -/
def tangentSheafIso :
    changeBase E X e (tangentSheaf E X) ≅ (Tangent.bundle (pure E X e)).data.sheaf :=
  (baseChangeDualIso E X e (HolomorphicDeRham.cotangent E X)).symm ≪≫
    ((InternalHom.dualFunctor (InternalHom.space (coordinateAtlas E X e).functions)).mapIso
      (cotangentSheafIso E X e).op).symm ≪≫
    (Dual.reverse (Tangent.bundle (pure E X e)).data).iso.symm

end IndexInterop
