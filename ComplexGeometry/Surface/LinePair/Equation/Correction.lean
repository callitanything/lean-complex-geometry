module

public import ComplexGeometry.Surface.LinePair.Equation.Components
public import ComplexGeometry.Surface.LinePair.Equation.Connection
import ComplexGeometry.Surface.LinePair.Equation.Scalars
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Surface.LinePair.Equation.Primitive
import ComplexGeometry.Surface.Metric.SelfDual.Projection
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# The correction term for the perturbed adjoint
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Complex
open scoped Manifold ContDiff TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)
local notation "J₀" => SmoothAlmostComplexStructure.ofComplexManifold E M

open Filter Set ComplexGeometry.SurfaceAnalysis.Potentials SmoothForm
open scoped Topology
local notation "Zf" => C^∞⟮D, M; 𝓘(ℝ,ℂ), ℂ⟯
local notation "L1" => SmoothForm D M ℝ 1
local notation "L2" => SmoothForm D M ℝ 2
local notation "R" => SmoothAlmostComplexStructure.covectorComplexStructure J₀

local notation "V₂" => Fin 2 → Zf
local notation "A₂" => Fin 2 → Fin 2 → L1
local notation "L3" => SmoothForm D M ℝ 3
local notation "L4" => SmoothForm D M ℝ 4

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {o : Manifold.Orientation 𝓘(ℝ,E) M (Fin (2+2))}

local notation "st₁" => (SmoothForm.hodgeStar o (k := 1) (l := 3) rfl)
local notation "st₃" => (SmoothForm.hodgeStar o (k := 3) (l := 1) rfl)

open SeibergWitten
local notation "L0" => SmoothForm D M ℝ 0
local notation "W" => (L0 × selfDualForms o)
variable (hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsCompatibleOrientation o)
local notation "OM" => (SmoothAlmostComplexStructure.kahlerTwoForm J₀ hJ.inner_apply_apply)

def correction (A : A₂) : (Fin 2 → W) →ₗ[ℝ] Fin 2 → L1 where
  toFun u i := st₃ (wedge (mextDerivₗ D 2 OM) (phase hJ (u i).2)) -
    (∑ j, (wedge (A i j) (u j).1 + wedge (R (A i j)) (phase hJ (u j).2))) +
    st₃ (∑ j, wedge (A j i) (residual hJ (u j).2))
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul,
      ← Finset.smul_sum, smul_add, smul_sub]
    simp only [Finset.sum_add_distrib,Finset.smul_sum,smul_add]

theorem correction_mul (A : A₂) (u : Fin 2 → W) (t : L0) (i : Fin 2) :
    correction hJ A (fun j ↦ deformationTargetMulRight o t (u j)) i =
      wedge (correction hJ A u i) t := by
  simp only [correction,LinearMap.coe_mk, AddHom.coe_mk,phase_mul,residual_mul,
    deformationTargetMulRight_apply_fst,shift_right,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply, map_sum, LinearMap.sum_apply,Finset.sum_add_distrib,
    hodgeStar_wedge_zero_right]

theorem correction_eq (A : A₂) (u : Fin 2 → W) (i : Fin 2) :
    asdDeformationFormalAdjoint o (u i) + correction hJ A u i =
      -(conn A (fun j ↦ scalar hJ (u j)) i +
        st₃ (dualDiff A (fun j ↦ residual hJ (u j).2) i)) := by
  rw [show u i = ((u i).1,(u i).2) from rfl, adjoint_split hJ]
  simp only [correction,LinearMap.coe_mk,AddHom.coe_mk,conn,dualDiff,δ,act,real_scalar,
    imag_scalar,map_sub, Finset.sum_add_distrib]
  abel

end ComplexGeometry.SurfaceAnalysis.Twist
