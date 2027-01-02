module

public import ComplexGeometry.Surface.Blowup.PointIncidence
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Biholomorphic germs of the complex plane with two coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PointBlowup

variable {f g : ℂ × ℂ → ℂ × ℂ} {c d : Bool} {z : ℂ}

theorem analyticAt_plane {p : ℂ × ℂ}
    (h : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f p) : AnalyticAt ℂ f p := by
  have hd : ContDiffAt ℂ 1 f p := h.contDiffAt.of_le (by simp)
  obtain ⟨V,hV,hf⟩ := hd.contDiffOn le_rfl (by simp)
  exact (hf.differentiableOn (by simp)).analyticAt_of_finiteDimensional hV

theorem isLocalDiffeomorphAt_plane_of_leftInverse {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g (f p))
    (he : g ∘ f =ᶠ[𝓝 p] id) :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f p := by
  apply isLocalDiffeomorphAt_of_bijective_fderiv
    (hf.eventually_analyticAt.mono fun _ h ↦ h.contDiffAt)
  have h := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hg.differentiableAt hf.differentiableAt,fderiv_id] at h
  have hi : Injective (fderiv ℂ f p) := by
    have hi : LeftInverse (fderiv ℂ g (f p)) (fderiv ℂ f p) :=
      fun x ↦ DFunLike.congr_fun h x
    exact hi.injective
  exact ⟨hi,LinearMap.injective_iff_surjective.mp
    (show Injective (fderiv ℂ f p).toLinearMap from hi)⟩

theorem analyticAt_model (c : Bool) (p : ℂ × ℂ) :
    AnalyticAt ℂ (model c) p := analyticAt_plane <|
  contMDiffAt_iff_contDiffAt.mpr (contDiff_model c).contDiffAt

theorem analyticAt_axis (c : Bool) (p : ℂ × ℂ) : AnalyticAt ℂ (axis c) p := by
  cases c
  · exact analyticAt_fst
  · exact analyticAt_snd

theorem model_smul (c : Bool) (x z : ℂ) : model c (x,z) = x • model c (1,z) := by
  cases c <;> simp [model, Prod.smul_mk, smul_eq_mul]

theorem axis_smul (c : Bool) (x : ℂ) (p : ℂ × ℂ) : axis c (x • p) = x * axis c p := by
  cases c <;> rfl

end PointBlowup

end ComplexGeometry
