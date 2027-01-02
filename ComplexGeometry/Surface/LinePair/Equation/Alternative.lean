module

public import ComplexGeometry.Surface.LinePair.Equation.Correction
public import ComplexGeometry.Surface.LinePair.Equation.Parallel
public import ComplexGeometry.Surface.Metric.Adjoint.Transfer
import ComplexGeometry.Surface.LinePair.Equation.Energy
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# The two alternatives for a solution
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

open ComplexGeometry.SurfaceAnalysis.Adjoint

include hJ in
theorem solution (A : A₂) (hk : PairDefect o) :
    ∃ u : Fin 2 → W, u ≠ 0 ∧
      ∀ i, conn A (fun j ↦ scalar hJ (u j)) i +
        st₃ (dualDiff A (fun j ↦ residual hJ (u j).2) i) = 0 := by
  let p := LinearEquiv.finTwoArrow ℝ W
  let q := LinearEquiv.finTwoArrow ℝ L1
  let Z := q.toLinearMap ∘ₗ correction hJ A ∘ₗ p.symm.toLinearMap
  have hz (f : C^∞⟮D, M; ℝ⟯) (s : W × W) :
      Z (Prod.map (deformationTargetMulRight o (ofFunction f))
         (deformationTargetMulRight o (ofFunction f)) s) =
      Prod.map (funSMulₗ f) (funSMulₗ f) (Z s) := by
    obtain ⟨v,rfl⟩ := p.surjective s
    let m := deformationTargetMulRight o (ofFunction f)
    have hr : Prod.map m m (p v) = p (fun j ↦ m (v j)) := rfl
    change Z (Prod.map m m (p v)) = _
    rw [hr]
    simp only [Z,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    have he (i : Fin 2) : correction hJ A (fun j ↦ m (v j)) i =
        funSMulₗ f (correction hJ A v i) := by
      rw [← wedge_ofFunction]
      exact correction_mul hJ A v (ofFunction f) i
    exact Prod.ext (he 0) (he 1)
  obtain ⟨s,hs,he⟩ := hk Z hz
  obtain ⟨u,rfl⟩ := p.surjective s
  refine ⟨u,fun h ↦ hs (by rw [h];rfl),?_⟩
  have ha : q ((fun j ↦ asdDeformationFormalAdjoint o (u j)) + correction hJ A u) = 0 := by
    simp only [Z,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] at he
    rw [map_add]
    exact he
  have heq : (fun j ↦ asdDeformationFormalAdjoint o (u j)) + correction hJ A u = 0 :=
    q.injective (ha.trans (map_zero q).symm)
  intro i
  have hi := congrFun heq i
  rw [Pi.add_apply,correction_eq,Pi.zero_apply,neg_eq_zero] at hi
  exact hi

variable [CompactSpace M] [T2Space M]

include hJ in
theorem alternative (d : finrank ℂ E = 2) {A : A₂} (h : Flat A) (hk : PairDefect o) :
    (∃ f : V₂, f ≠ 0 ∧ ∀ i, conn A f i = 0) ∨
    (∃ γ : Fin 2 → L2, γ ≠ 0 ∧ (∀ i, AntiForm (γ i)) ∧ ∀ i, dualDiff A γ i = 0) := by
  obtain ⟨u,hu,he⟩ := solution hJ A hk
  let f := fun i ↦ scalar hJ (u i)
  let γ := fun i ↦ residual hJ (u i).2
  have hγ : ∀ i, AntiForm (γ i) := fun i ↦ residual_anti_form hJ (u i)
  obtain ⟨ha,hb⟩ := separate o d h f hγ he
  by_cases hf : f = 0
  · right
    refine ⟨γ,fun h ↦ hu ?_,hγ,hb⟩
    funext i
    exact scalar_residual hJ (u i) (congrFun hf i) (congrFun h i)
  · exact .inl ⟨f,hf,ha⟩

end ComplexGeometry.SurfaceAnalysis.Twist
