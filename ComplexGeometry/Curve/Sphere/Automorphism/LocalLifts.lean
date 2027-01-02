module

public import ComplexGeometry.Curve.Sphere.Automorphism.Coordinates
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Local holomorphic lifts of sphere valued maps to homogeneous coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

variable {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B] {U : Set B} {b₀ : B}

theorem exists_local_homogeneous_coordinates {f : B → RiemannSphere}
    (hf : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ f U) (ho : IsOpen U) (hb : b₀ ∈ U) :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∧
      ∃ a c : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a V ∧ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c V ∧
        ∀ b ∈ V, HasHomogeneousCoordinates (f b) (a b) (c b) := by
  let i := hyperplane.indexAt (f b₀)
  let V := U ∩ f ⁻¹' (hyperplane.domain i : Set RiemannSphere)
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage ho (hyperplane.domain i).isOpen
  have hh (s : hyperplane.sections) :
      ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (hyperplane.coeff s.val i ∘ f) V :=
    (s.property i).comp (hf.mono inter_subset_left) (fun _ hz ↦ hz.2)
  refine ⟨V,hV,⟨hb,hyperplane.mem_domain _⟩,inter_subset_left,_,_,
    hh (linearForm 1 0),hh (linearForm 0 1),fun b h ↦ ?_⟩
  exact ⟨_,hyperplane.factor_ne_zero (hyperplane.mem_domain (f b)) h.2,rfl,rfl⟩

end ComplexGeometry.RiemannSphere
