module

import ComplexGeometry.Curve.Sphere.Automorphism.ThreePoints
import ComplexGeometry.Curve.Sphere.Automorphism.LocalLifts
public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear

/-!
# Holomorphic matrix representatives for families of sphere automorphisms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

variable {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B] {U : Set B} {b₀ : B}

/-- Holomorphic motion of three points suffices. The neighborhood works
simultaneously for all points of the sphere, including poles. -/
theorem exists_local_fractionalLinear
    {f : B → RiemannSphere → RiemannSphere}
    (hf : ∀ t ∈ U, ∃ e : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere, f t = e)
    (hi : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t infinity) U)
    (hz : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t ↑(0 : ℂ)) U)
    (h₁ : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t ↑(1 : ℂ)) U)
    (ho : IsOpen U) (hb₀ : b₀ ∈ U) :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∧
      ∃ a b c d : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b V ∧ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d V ∧
        ∀ t ∈ V, ∃ h : a t * d t - b t * c t ≠ 0,
          f t = fractionalLinear (a t) (b t) (c t) (d t) h := by
  obtain ⟨P,hP,hp,hpu,a,c,ha,hc,hac⟩ := exists_local_homogeneous_coordinates hi ho hb₀
  obtain ⟨Q,hQ,hq,hqp,b,d,hb,hd,hbd⟩ := exists_local_homogeneous_coordinates (hz.mono hpu) hP hp
  obtain ⟨V,hV,hv,hvq,x,y,hx,hy,hxy⟩ := exists_local_homogeneous_coordinates
    (h₁.mono (hqp.trans hpu)) hQ hq
  have hvp := hvq.trans hqp
  have hvu := hvp.trans hpu
  have ha' := ha.mono hvp
  have hc' := hc.mono hvp
  have hb' := hb.mono hvq
  have hd' := hd.mono hvq
  let r : B → ℂ := fun t ↦ x t * d t - b t * y t
  let s : B → ℂ := fun t ↦ a t * y t - x t * c t
  have hr : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ r V := (hx.mul hd').sub (hb'.mul hy)
  have hs : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ s V := (ha'.mul hy).sub (hx.mul hc')
  refine ⟨V,hV,hv,hvu,_,_,_,_,hr.mul ha',hs.mul hb',hr.mul hc',hs.mul hd',?_⟩
  intro t ht
  obtain ⟨e,he⟩ := hf t (hvu ht)
  have hu := hac t (hvp ht)
  have hw := hbd t (hvq ht)
  have hz' := hxy t ht
  rw [he] at hu hw hz' ⊢
  exact fractionalLinear_of_three_points e hu hw hz'

end ComplexGeometry.RiemannSphere
