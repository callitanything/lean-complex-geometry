module

public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Parametrized rational fibers over an open part of the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] in
include hf in
theorem rational_fibers_tubeProjection (U : Opens B) :
    ∀ b : U, ∃ j : RiemannSphere → fiberTube hp.continuous U,
      IsEmbeddedRationalCurve E j ∧ range j = tubeProjection hp.continuous U ⁻¹' {b} := by
  intro b
  obtain ⟨i,hi,hr⟩ := hf b.val
  have he (z) : p (i z) = b.val := hr.le (mem_range_self z)
  let j : RiemannSphere → fiberTube hp.continuous U :=
    fun z ↦ ⟨i z,show p (i z) ∈ U from (he z).symm ▸ b.property⟩
  have hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp hi.holomorphic
  refine ⟨j,⟨hj,(Topology.IsEmbedding.subtypeVal.of_comp_iff (f := j)).mp hi.embedding,?_⟩,?_⟩
  · intro z v w hv
    have hi' := hi.immersion z
    change Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (Subtype.val ∘ j) z) at hi'
    rw [mfderiv_comp z ((isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E)
          (fiberTube hp.continuous U) (j z)).mdifferentiableAt (by simp))
      ((hj z).mdifferentiableAt (by simp))] at hi'
    apply hi'
    simp only [ContinuousLinearMap.comp_apply,hv]
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact Subtype.ext (he z)
    · intro hx
      have he' : tubeProjection hp.continuous U x = b := hx
      obtain ⟨z,hz⟩ := hr.ge (show x.val ∈ p ⁻¹' {b.val} from congrArg Subtype.val he')
      exact ⟨z,Subtype.ext hz⟩

end ComplexGeometry
