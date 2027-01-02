module

public import ComplexGeometry.Manifold.FiberBundle.Transition
import ComplexGeometry.Curve.Sphere.Automorphism.Family
public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear

/-!
# Holomorphic projective linear transitions of sphere bundles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicBundleChart

open RiemannSphere

variable {E D M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  {p : M → B} {U U' : Set B} {b₀ : B}
variable (s : HolomorphicBundleChart E D ℂ RiemannSphere p U)
  (t : HolomorphicBundleChart E D ℂ RiemannSphere p U')

/-- On a neighborhood of every base point in the overlap, the
transition from $s$ to $t$ has one holomorphic matrix representative. -/
theorem exists_fractionalLinear_change (hb₀ : b₀ ∈ U ∩ U') :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∩ U' ∧
      ∃ a b c d : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b V ∧ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d V ∧
        ∀ x ∈ V, ∃ h : a x * d x - b x * c x ≠ 0,
          s.change t x = fractionalLinear (a x) (b x) (c x) (d x) h := by
  have hh (z : RiemannSphere) :
      ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun x ↦ s.change t x z) (U ∩ U') := by
    have hm : ContMDiff 𝓘(ℂ,D) (𝓘(ℂ,D).prod 𝓘(ℂ)) ∞ (fun x : B ↦ (x,z)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (s.contMDiffOn_change t).comp hm.contMDiffOn (fun _ hx ↦ ⟨hx,mem_univ _⟩)
  exact exists_local_fractionalLinear
    (f := s.change t) (fun _ hx ↦ s.exists_change_equiv t hx) (hh _) (hh _) (hh _)
    (s.isOpen.inter t.isOpen) hb₀

end ComplexGeometry.HolomorphicBundleChart
