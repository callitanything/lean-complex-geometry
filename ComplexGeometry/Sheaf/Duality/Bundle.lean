module

public import ComplexGeometry.Sheaf.Comparison.ANNS.HomBaseChange
public import ComplexGeometry.Sheaf.Comparison.ANNS.TensorBaseChange
import ComplexGeometry.Sheaf.Module.Hom.Frame
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation
public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.CanonicalLine
public import ComplexGeometry.Sheaf.Duality.Groups.Basic
public import ComplexGeometry.Sheaf.Duality.Groups.Equivalence

/-!
# Serre duality for holomorphic vector bundles

On a compact Hausdorff complex manifold of dimension `n` let `N` be a module
with local frames of fixed rank. The cohomology of `N` in degree `q` is dual
to that of `K ⊗ N^∨` in degree `n - q`. No connectedness and no Kähler
condition is assumed.

The manifold lies in `Type` as in `moduleCohomology`. The finite-dimensional
complex chart model may lie in a larger universe.
-/

public noncomputable section

open Module TopologicalSpace IsManifold CategoryTheory
open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.Ringed.Modules ANNS.ChapterII.Ringed.RankDescent
open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule AnalyticGeometry.CartanSerre

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- The coefficients dual to `N`. -/
abbrev dualCoefficients : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  moduleTensor (canonicalLine E M).moduleSheaf (moduleDual N)

/-- The twisted dual of the comparison is `K ⊗ N^∨`. The canonical line is
read in the coordinates of `e`. -/
@[expose] def twistBundleIso : Serre.twist (ANNSComparison.pure E M e) (changeBase E M e N) ≅
    changeBase E M e (dualCoefficients E M N) :=
  (RankDescent.tensorSecond (X := InternalHom.space (coordinateAtlas E M e).functions)
    (Tangent.omega (ANNSComparison.pure E M e) n)).mapIso (baseChangeDualIso E M e N) ≪≫
  (Modules.tensor (X := InternalHom.space (coordinateAtlas E M e).functions)
    (changeBase E M e (moduleDual N))).mapIso (canonicalIso E M e) ≪≫
  baseChangeTensorIso E M e (canonicalLine E M).moduleSheaf (moduleDual N)

/-- A product of a top form and a linear form keeps its two factors. -/
theorem twistBundleIso_pure (U : Opens M)
    (w : (Tangent.omega (ANNSComparison.pure E M e) n).val.obj (Opposite.op U))
    (f : (InternalHom.dual (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e N)).val.obj (Opposite.op U)) :
    (twistBundleIso E M e N).hom.val.app (Opposite.op U) (pureTensor
      (X := InternalHom.space (coordinateAtlas E M e).functions) (U := U) w f) =
      sectionTensor (A := (canonicalLine E M).moduleSheaf) (B := moduleDual N)
        ((canonicalIso E M e).hom.val.app (Opposite.op U) w)
        ((baseChangeDualIso E M e N).hom.val.app (Opposite.op U) f) := by
  let X := InternalHom.space (coordinateAtlas E M e).functions
  let f' := (baseChangeDualIso E M e N).hom.val.app (Opposite.op U) f
  let G := (Modules.tensor (X := X) (changeBase E M e (moduleDual N))).map (canonicalIso E M e).hom
  let B := baseChangeTensorIso E M e (canonicalLine E M).moduleSheaf (moduleDual N)
  have h₁ := pureTensor_second (X := X) (baseChangeDualIso E M e N).hom (U := U) w f
  have h₂ := pureTensor_first (X := X) (N := changeBase E M e (moduleDual N))
    (canonicalIso E M e).hom (U := U) w f'
  exact (congrArg (fun t ↦ B.hom.val.app (Opposite.op U) (G.val.app (Opposite.op U) t)) h₁).trans
    ((congrArg (B.hom.val.app (Opposite.op U)) h₂).trans
      (baseChangeMap_pure E M e (canonicalLine E M).moduleSheaf (moduleDual N) U _ _))

/-- Cohomology of the dual coefficients through the comparison. -/
@[expose] def groupDualBundle (q : ℕ) :
    Serre.Group (coordinateAtlas E M e) (Serre.twist (ANNSComparison.pure E M e)
      (changeBase E M e N)) q ≃ₗ[ℂ] moduleCohomology (dualCoefficients E M N) q := by
  let _ := scalarModule (Serre.twist (ANNSComparison.pure E M e) (changeBase E M e N))
    (coordinateAtlas E M e).object.scalar q
  exact throughIso E M e _ _ (twistBundleIso E M e N) q

variable [T2Space M] [CompactSpace M] {r : ℕ}

variable {N} in
/-- Duality through a presentation of `N` as the sheaf of sections of a bundle. -/
@[expose] def serreDualityOf {B : HolBundle.Object (coordinateAtlas E M e) r}
    (u : changeBase E M e N ≅ B.sheaf) {q l : ℕ} (h : q + l = n) :
    moduleCohomology N q ≃ₗ[ℂ] Module.Dual ℂ (moduleCohomology (dualCoefficients E M N) l) :=
  (groupComparison E M e N q).symm.trans
    ((groupEquiv (ANNSComparison.pure E M e) u h).trans (groupDualBundle E M e N l).symm.dualMap)

variable {N} in
theorem serreDualityOf_apply {B : HolBundle.Object (coordinateAtlas E M e) r}
    (u : changeBase E M e N ≅ B.sheaf) {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (dualCoefficients E M N) l) :
    serreDualityOf E M e u h x y = groupEquiv (ANNSComparison.pure E M e) u h
      ((groupComparison E M e N q).symm x) ((groupDualBundle E M e N l).symm y) := rfl

variable (hf : HasLocalFrames N r)

/-- Serre duality in complementary degrees, through the bundle recovered from
local frames. On classes of forms it integrates the product with the form in the
dual bundle on the left. For fixed cohomology classes, `serreDualityEquiv_change`
in `ComplexGeometry.Sheaf.Duality.PairingCoordinates` gives the value in coordinates
`e` as the value in `e'` multiplied by the determinant of `e ∘ e'.symm`. -/
@[expose] def serreDualityEquiv {q l : ℕ} (h : q + l = n) :
    moduleCohomology N q ≃ₗ[ℂ] Module.Dual ℂ (moduleCohomology (dualCoefficients E M N) l) :=
  serreDualityOf E M e (framedBundleIso E M e N hf) h

variable {N}

include hf in
/-- In complementary degrees, the cohomology of a sheaf `N` with local frames of fixed
rank and that of `K ⊗ N^∨` have the same complex dimension. -/
theorem finrank_serreDuality {q l : ℕ} (h : q + l = finrank ℂ E) :
    finrank ℂ (moduleCohomology N q) = finrank ℂ (moduleCohomology (dualCoefficients E M N) l) :=
  (serreDualityEquiv E M (ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ).symm) N hf
    h).finrank_eq.trans Subspace.dual_finrank_eq

include hf in
/-- The same equality with homomorphisms to the canonical line. -/
theorem finrank_serreDuality_hom {q l : ℕ} (h : q + l = finrank ℂ E) :
    finrank ℂ (moduleCohomology N q) =
      finrank ℂ (moduleCohomology (moduleHom N (canonicalLine E M).moduleSheaf) l) :=
  (finrank_serreDuality E M hf h).trans
    (moduleCohomologyEquiv l (tensorDualIso (canonicalLine E M).moduleSheaf hf)).finrank_eq

end ComplexGeometry.SerreDuality
