module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.Derivative.LocalInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Coordinates of individual branches from equal-value extension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) {x : X}

theorem modelDifferential_curveParameter (b : B) (v : ℂ) :
    modelDifferential ℂ ℂ (curveParameter b) b v = v := by
  have hc := (isLocalDiffeomorphAt_chartAt (mem_chart_source ℂ b)).contMDiffAt
  have hd := ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.sub
    (hasMFDerivAt_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (chartAt ℂ b b) b)).mfderiv
  change mfderiv 𝓘(ℂ) 𝓘(ℂ) ((chartAt ℂ b : B → ℂ) - fun _ ↦ chartAt ℂ b b) b v = v
  rw [hd]
  change (mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ b) b v : ℂ) - 0 = v
  rw [sub_zero]
  exact (DFunLike.congr_fun (mfderiv_chartAt_eq_tangentCoordChange
    (I := 𝓘(ℂ)) (mem_chart_source ℂ b)) v).trans
      (tangentCoordChange_self (I := 𝓘(ℂ)) (mem_extChartAt_source b))

namespace holomorphicGerms

variable (h : ExtendsEqualValues hi x)
include h

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem ExtendsEqualValues.exists_coordinate (b : B) (hb : i b = x) :
    ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧ f x = 0 ∧
      f ∘ i =ᶠ[𝓝 b] curveParameter b ∧
      ∀ c, i c = x → c ≠ b → f ∘ i =ᶠ[𝓝 c] fun _ ↦ 0 := by
  classical
  let u (c : ↥(i ⁻¹' {x})) : holomorphicGerms ℂ c.val :=
    if c.val = b then ofFun (contMDiffAt_curveParameter c.val) else 0
  have hv (c : ↥(i ⁻¹' {x})) : value (u c) = 0 := by
    unfold u
    split <;> simp
  obtain ⟨v,he⟩ := h u (fun c d ↦ (hv c).trans (hv d).symm)
  obtain ⟨f,hf,rfl⟩ := exists_rep v
  have hh (c : B) (hc : i c = x) : pullbackAt hi hc (ofFun hf) = u ⟨c,hc⟩ :=
    congrFun he ⟨c,hc⟩
  have hz : f x = 0 := by
    have he' := congrArg value (hh b hb)
    rw [value_pullbackAt,value_ofFun] at he'
    exact he'.trans (hv ⟨b,hb⟩)
  refine ⟨f,hf,hz,?_,?_⟩
  · have hy := hh b hb
    subst hb
    rw [pullbackAt_rfl,pullback_ofFun] at hy
    apply (ofFun_eq_iff (hf.comp b (hi b)) (contMDiffAt_curveParameter b)).mp
    simpa only [u,↓reduceIte] using hy
  · intro c hc hcb
    have hy := hh c hc
    subst hc
    rw [pullbackAt_rfl,pullback_ofFun] at hy
    apply (ofFun_eq_iff (hf.comp c (hi c)) (g := fun _ ↦ 0) contMDiffAt_const).mp
    change ofFun (hf.comp c (hi c)) = 0
    simpa only [u,hcb,↓reduceIte] using hy

end holomorphicGerms

end ComplexGeometry
