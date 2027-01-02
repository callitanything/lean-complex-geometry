module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveMinimalPower
public import ANNS.ChapterII.CechLerayComparison
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Sheaf.Comparison.Real.CechRealInjection

/-!
# Čech primitives of section multiples of an integral class
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type*} (F : LineCocycle E X ι) (s : F.sections)

/-- Send an integer-valued locally constant function to its multiple of a
power of the section. -/
def integralPowerSheafMap (n : ℕ) : GX (TopCat.of X) ℤ ⟶ additiveSheaf ((F.power n).moduleSheaf) :=
  constantToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom ≫
    additiveSheafMap (trivialModuleIso E X).inv ≫
    additiveSheafMap ((F.power n).sectionsEquivHom (F.powSection s n)).moduleMap

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the integer-to-line map in the preferred coordinates. -/
theorem integralPowerSheafMap_app (n : ℕ) (U : Opens X) (v : (GX (TopCat.of X) ℤ).obj.obj (op U)) (x : U) :
    (show (F.power n).sectionsOn U from
      (F.integralPowerSheafMap s n).hom.app (op U) v).val x = (v.val x : ℂ) * s.val x.val ^ n := by
  change (((F.power n).sectionsEquivHom (F.powSection s n)).mapOn U
    ((trivialModuleIso E X).inv.val.app (op U)
      ((constantToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom).hom.app (op U) v))).val x = _
  change (F.powSection s n).val x.val *
    (((trivialModuleIso E X).inv.val.app (op U)
      ((constantToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom).hom.app (op U) v)) :
        (trivial E X).sectionsOn U).val x = _
  rw [trivialModuleIso_inv_apply,constantToHolomorphic_app,powSection_apply]
  change s.val x.val ^ n * (v.val x : ℂ) = (v.val x : ℂ) * s.val x.val ^ n
  ring

/-- The given integer cocycle admits a line-valued primitive on the same cover. -/
theorem integral_power_cech_primitive_of_fixed_cover (n : ℕ)
    (U : X → Opens X) (hu : iSup U = ⊤)
    (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hkill : powerSectionCohomologyMap F s n 1
      ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
        (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)))) = 0) :
    ∃ c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0,
      d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
        cm U (F.integralPowerSheafMap s n) 1 z := by
  let G := additiveSheaf ((F.power n).moduleSheaf)
  let φ := F.integralPowerSheafMap s n
  have hc : d G U 1 (cm U φ 1 z) = 0 := by rw [d_cm,hz,map_zero]
  have hk : kappa G 1 hu (cl (cm U φ 1 z) hc) = 0 := by
    rw [← cl_cm, kappa_natural]
    dsimp only [φ,integralPowerSheafMap]
    rw [Sheaf.H.map_comp_apply,Sheaf.H.map_comp_apply]
    change powerSectionCohomologyMap F s n 1
      ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
        (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)))) = 0
    exact hkill
  have hcz : cl (cm U φ 1 z) hc = 0 := by
    apply (degree_one_inj G hu)
    simpa only [map_zero] using hk
  exact (cl_zero_iff _ _).mp hcz

/-- Evaluation of the primitive cocycle in the original line bundle. -/
theorem integralPower_primitive_sub (n : ℕ) (U : X → Opens X)
    (z : A (GX (TopCat.of X) ℤ) U 1)
    (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (i j : X) (x : (U i ⊓ U j : Opens X)) :
    (show (F.power n).sectionsOn (U j) from
      point (additiveSheaf ((F.power n).moduleSheaf)).obj U c j le_rfl).val ⟨x.val,x.property.2⟩ -
    (show (F.power n).sectionsOn (U i) from
      point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl).val ⟨x.val,x.property.1⟩ =
      ((edge (GX (TopCat.of X) ℤ).obj U z i j inf_le_left inf_le_right).val x : ℂ) * s.val x.val ^ n := by
  let K := F.power n
  let G := additiveSheaf K.moduleSheaf
  let V := U i ⊓ U j
  let φ := F.integralPowerSheafMap s n
  have he : edge G.obj U (cm U φ 1 z) i j inf_le_left inf_le_right =
      φ.hom.app (op V) (edge (GX (TopCat.of X) ℤ).obj U z i j inf_le_left inf_le_right) := by
    unfold edge part
    rw [cm_apply]
    exact ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE _).op) _ |>.symm
  have hd := delta_zero G.obj U c i j inf_le_left inf_le_right
  change edge G.obj U (d G U 0 c) i j inf_le_left inf_le_right = _ at hd
  rw [hc, he] at hd
  have hv := congrArg (fun a : G.obj.obj (op V) ↦ (show K.sectionsOn V from a).val x) hd
  change (show K.sectionsOn V from φ.hom.app (op V)
      (edge (GX (TopCat.of X) ℤ).obj U z i j inf_le_left inf_le_right)).val x =
    (show K.sectionsOn V from point G.obj U c j inf_le_right).val x -
    (show K.sectionsOn V from point G.obj U c i inf_le_left).val x at hv
  have hpoint (k : X) (hk : V ≤ U k) :
      (show K.sectionsOn V from point G.obj U c k hk).val x =
      (show K.sectionsOn (U k) from point G.obj U c k le_rfl).val ⟨x.val,hk x.property⟩ := by
    have hp : res G.obj hk (point G.obj U c k le_rfl) = point G.obj U c k hk := by
      unfold point part
      exact res_res G.obj hk _ _
    rw [← hp]
    rfl
  rw [hpoint j inf_le_right, hpoint i inf_le_left] at hv
  have hφ := F.integralPowerSheafMap_app s n V
    (edge (GX (TopCat.of X) ℤ).obj U z i j inf_le_left inf_le_right) x
  exact hv.symm.trans hφ

end ComplexGeometry.LineCocycle
