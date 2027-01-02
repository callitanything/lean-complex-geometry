module
import ComplexGeometry.Algebra.AlternatingForm.PlaneWedgeRank
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import ComplexGeometry.Manifold.OneForm.Holomorphic.LocallyConstant
public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Restriction of a degenerate differential wedge -/

public section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {i : B → X} {f g : X → ℂ} {b : B}

/-- If the first function vanishes on the curve and has nonzero differential,
then degeneracy of the wedge kills the derivative of the second along the curve. -/
theorem restriction_differential_eq_zero_of_wedge (k : Basis (Fin 2) ℂ E)
    (hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ i b)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (i b))
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (i b))
    (hzero : (f ∘ i) =ᶠ[𝓝 b] 0)
    (hfn : modelDifferential E ℂ f (i b) ≠ 0)
    (hw : planeWedge k (modelDifferential E ℂ f (i b)) (modelDifferential E ℂ g (i b)) = 0) :
    modelDifferential ℂ ℂ (g ∘ i) b = 0 := by
  have hfc : modelDifferential ℂ ℂ (f ∘ i) b =
      (modelDifferential E ℂ f (i b)).comp (modelDifferential ℂ E i b) :=
    congrArg ContinuousLinearMap.toLinearMap
      (mfderiv_comp b (hf.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)))
  have hgc : modelDifferential ℂ ℂ (g ∘ i) b =
      (modelDifferential E ℂ g (i b)).comp (modelDifferential ℂ E i b) :=
    congrArg ContinuousLinearMap.toLinearMap
      (mfderiv_comp b (hg.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)))
  have hz : modelDifferential ℂ ℂ (f ∘ i) b = 0 := by
    have he := hzero.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
    change mfderiv 𝓘(ℂ) 𝓘(ℂ) (f ∘ i) b = mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun _ : B ↦ 0) b at he
    rw [mfderiv_const] at he
    exact congrArg ContinuousLinearMap.toLinearMap he
  have hw' : planeWedge k (modelDifferential E ℂ g (i b)) (modelDifferential E ℂ f (i b)) = 0 := by
    rw [planeWedge_swap,hw,neg_zero]
  rw [hgc]
  apply LinearMap.ext
  intro v
  have hv : modelDifferential E ℂ f (i b) (modelDifferential ℂ E i b v) = 0 := by
    have h := congrArg (fun T : ℂ →ₗ[ℂ] ℂ ↦ T v) (hfc.symm.trans hz)
    exact h
  exact eq_zero_of_planeWedge_eq_zero k hw' hfn hv

/-- Along a curve contained in a regular level, a zero differential wedge
makes the restriction of the second function locally constant. -/
theorem locallyConstant_restriction_of_wedge [IsManifold 𝓘(ℂ,E) ∞ X]
    [IsManifold 𝓘(ℂ) ∞ B] (k : Basis (Fin 2) ℂ E)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)
    (hzero : ∀ b, f (i b) = 0)
    (hfn : ∀ b, modelDifferential E ℂ f (i b) ≠ 0)
    (hw : ∀ b, planeWedge k (modelDifferential E ℂ f (i b)) (modelDifferential E ℂ g (i b)) = 0) :
    IsLocallyConstant (g ∘ i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b
  apply eventually_eq_of_mvfderiv_zero (E := ℂ)
  filter_upwards [] with a
  refine ⟨(hg.comp hi) a, ?_⟩
  have hz := restriction_differential_eq_zero_of_wedge k (hi a) (hf (i a)) (hg (i a))
    (Eventually.of_forall hzero) (hfn a) (hw a)
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun p : ℂ →ₗ[ℂ] ℂ ↦ p v) hz
  change (mvfderiv 𝓘(ℂ) (g ∘ i) a) v = 0
  exact hv

end ComplexGeometry
