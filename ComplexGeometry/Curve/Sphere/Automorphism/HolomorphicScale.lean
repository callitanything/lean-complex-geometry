module

import ComplexGeometry.Curve.Sphere.Automorphism.Scale
public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear

/-!
# A holomorphic scalar comparing two representatives
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

variable {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B] {U : Set B}

/-- Recover the factor by pairing the first row of the second matrix
with a column of the adjugate of the first. Only the first row of the
second matrix needs an explicit regularity assumption. -/
theorem exists_scale_of_fractionalLinear_eq
    {a b c d u v w t : B → ℂ}
    (ha : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a U) (hb : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b U)
    (hc : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c U) (hd : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d U)
    (hu : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ u U) (hv : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ v U)
    (he : ∀ x ∈ U, ∃ (h : a x * d x - b x * c x ≠ 0) (k : u x * t x - v x * w x ≠ 0),
      fractionalLinear (u x) (v x) (w x) (t x) k =
        fractionalLinear (a x) (b x) (c x) (d x) h) :
    ∃ r : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ r U ∧
      ∀ x ∈ U, r x ≠ 0 ∧ u x = r x*a x ∧ v x = r x*b x ∧
        w x = r x*c x ∧ t x = r x*d x := by
  refine ⟨fun x ↦ (u x * d x - v x * c x) / (a x * d x - b x * c x),?_,?_⟩
  · exact ((hu.mul hd).sub (hv.mul hc)).div₀ ((ha.mul hd).sub (hb.mul hc))
      (fun x hx ↦ (he x hx).choose)
  · intro x hx
    obtain ⟨h,k,he'⟩ := he x hx
    obtain ⟨r,hr,h₁,h₂,h₃,h₄⟩ := (fractionalLinear_eq_iff h k).mp he'
    have hh : (u x * d x - v x * c x) / (a x * d x - b x * c x) = r := by
      rw [div_eq_iff h,h₁,h₂]
      ring
    dsimp only
    rw [hh]
    exact ⟨hr,h₁,h₂,h₃,h₄⟩

end ComplexGeometry.RiemannSphere
