module

public import ComplexGeometry.Surface.LinePair.Equation.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Splitting the adjoint with respect to the complex structure
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold
open scoped Manifold RealInnerProductSpace ContDiff
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {o : Manifold.Orientation 𝓘(ℝ,E) M (Fin (2+2))}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ,E) M}
  (hJ : J.IsCompatibleOrientation o)

local notation "ΩJ" => (J.kahlerTwoForm hJ.inner_apply_apply)
local notation "R" => J.covectorComplexStructure
local notation "⋆₃" => (SmoothForm.hodgeStar o (k := 3) (l := 1) rfl)

omit [FiniteDimensional ℝ E]
    [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E fun x : M ↦ TangentSpace 𝓘(ℝ, E) x] in
theorem mone (a : SmoothForm D M ℝ 1) : (-1:ℝ) • a = -a := neg_one_smul ℝ a
omit [FiniteDimensional ℝ E]
    [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, E) x]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E fun x : M ↦ TangentSpace 𝓘(ℝ, E) x] in
theorem sone (a : SmoothForm D M ℝ 1) : (1:ℝ) • a = a := one_smul ℝ a

theorem star_omega (a : SmoothForm D M ℝ 1) :
    ⋆₃ (SmoothForm.wedge ΩJ a) = R a := by
  have h := SmoothForm.hodgeStar_hodgeStar o (show 1 + 3 = 2 + 2 from rfl)
    (show 3 + 1 = 2 + 2 from rfl) (R a)
  rw [hJ.hodgeStar_eq_wedge_kahlerTwoForm, AlmostComplexStructure.apply_apply,
    map_neg,map_neg] at h
  rw [show (-1:ℝ)^(1*3:ℕ) = -1 by norm_num, mone] at h
  exact neg_inj.mp h

def alphaR (J : SmoothAlmostComplexStructure D M) (u t : SmoothForm D M ℝ 0) :
    SmoothForm D M ℝ 1 :=
  mextDerivₗ D 0 u + J.covectorComplexStructure (mextDerivₗ D 0 t)

open SeibergWitten

theorem adjoint_split (u : SmoothForm D M ℝ 0) (b : SmoothForm.selfDualForms o) :
    asdDeformationFormalAdjoint o (u,b) =
      -alphaR J u (phase hJ b) - ⋆₃ (mextDerivₗ D 2 (residual hJ b)) -
        ⋆₃ (SmoothForm.wedge (mextDerivₗ D 2 ΩJ) (phase hJ b)) := by
  rw [asdDeformationFormalAdjoint_apply,
    SmoothForm.codifferential_apply o _ (show 2 + 1 + 1 = 2 + 2 from rfl),
    SmoothForm.mem_selfDualForms.mp b.property, alphaR, residual_apply, map_sub,
    map_smul, SmoothForm.mextDerivₗ_wedge ΩJ (phase hJ b)]
  change _ = -(_ + _) - ⋆₃ (_ - (SmoothForm.wedge (mextDerivₗ D 2 ΩJ) (phase hJ b) +
    (-1:ℝ)^2 • SmoothForm.wedge ΩJ (mextDerivₗ D 0 (phase hJ b)))) - _
  rw [map_sub,map_add,map_smul,map_smul,star_omega hJ]
  rw [show (-1:ℝ)^((2+2)*(1+2)+1:ℕ) = -1 by norm_num, mone,
    show (-1:ℝ)^2 = 1 by norm_num, sone,smul_neg]
  abel

end ComplexGeometry.SurfaceAnalysis.Twist
