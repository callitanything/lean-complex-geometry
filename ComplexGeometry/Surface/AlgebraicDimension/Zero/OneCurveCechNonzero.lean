module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCechDivision
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCechFactor
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCech
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Sheaf.Comparison.Real.CechRealInjection

/-!
# Nonvanishing of a first-killed Čech primitive on a smooth curve
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- A primitive of the first killed power cannot vanish everywhere on the curve. -/
theorem IsReducedSection.exists_nonzero_cech_primitive_on_normalization
    (dim : finrank ℂ E = 2) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (Y : CompactNormalization E S)
    (m : ℕ) (U : X → Opens X) (hu : iSup U = ⊤)
    (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (c : A (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)) U 0)
    (hc : d (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s (m + 1)) 1 z)
    (hprev : powerSectionCohomologyMap F s m 1
      ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
        (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)))) ≠ 0) :
    ∃ (i : X) (y : Y.Source) (hy : Y.map y ∈ U i),
      (show (F.power (m + 1 : ℕ)).sectionsOn (U i) from
        point (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)).obj U c i le_rfl).val
          ⟨Y.map y,hy⟩ ≠ 0 := by
  classical
  by_contra h
  push Not at h
  let K := F.power (m + 1 : ℕ)
  let H := additiveSheaf (F.homLine K).moduleSheaf
  let G := additiveSheaf K.moduleSheaf
  let α := additiveSheafMap (contractSection s K).moduleMap
  obtain ⟨b,hb⟩ := hr.exists_cech_division_of_normal_vanishing dim hsm Y (m + 1) U c h
  obtain ⟨e,he⟩ := integralPowerSheafMap_succ_factor (F := F) (s := s) m
  let ψ := F.integralPowerSheafMap s m ≫ additiveSheafMap e.symm.hom.moduleMap
  have hfac : ψ ≫ α = F.integralPowerSheafMap s (m + 1) := he.symm
  have hinj : Injective (cm U α 1) := by
    intro v w hvw
    funext t
    have hh := congrFun hvw t
    change (contractSection s K).mapOn (meet (X := TopCat.of X) U t) (v t) =
      (contractSection s K).mapOn (meet (X := TopCat.of X) U t) (w t) at hh
    exact (injective_contractSection_mapOn_of_dense K hr.dense_nonzero _) hh
  have hdb : d H U 0 b = cm U ψ 1 z := by
    apply hinj
    calc
      cm U α 1 (d H U 0 b) = d G U 0 (cm U α 0 b) := (d_cm α b).symm
      _ = cm U (F.integralPowerSheafMap s (m + 1)) 1 z := by rw [hb,hc]
      _ = cm U α 1 (cm U ψ 1 z) := by rw [cm_comp,hfac]
  have hclosed : d H U 1 (cm U ψ 1 z) = 0 := by rw [d_cm,hz,map_zero]
  have hcl : cl (cm U ψ 1 z) hclosed = 0 := (cl_zero_iff _ _).mpr ⟨b,hdb⟩
  have hsheaf : Sheaf.H.map ψ 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) = 0 := by
    have heq : Sheaf.H.map ψ 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) =
        kappa H 1 hu (cl (cm U ψ 1 z) hclosed) := by rw [← cl_cm,kappa_natural]
    rw [heq,hcl,map_zero]
  have hmap : (moduleCohomologyEquiv 1 e.moduleIso).symm
      (powerSectionCohomologyMap F s m 1
        ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
          (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz))))) = 0 := by
    dsimp only [ψ,integralPowerSheafMap] at hsheaf
    rw [Sheaf.H.map_comp_apply,Sheaf.H.map_comp_apply,Sheaf.H.map_comp_apply] at hsheaf
    exact hsheaf
  apply hprev
  apply (moduleCohomologyEquiv 1 e.moduleIso).symm.injective
  simpa using hmap

end ComplexGeometry.LineCocycle
