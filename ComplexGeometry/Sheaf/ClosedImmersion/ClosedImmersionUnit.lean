module

import ComplexGeometry.Divisor.Hypersurface.ImmersionSections
public import Oka.LocalImage
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit

/-!
# Exactness on the right for restriction to a closed submanifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable {κ : Type*} (K : LineCocycle E M κ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

theorem epi_pullbackUnit (he : Topology.IsClosedEmbedding i)
    (hd : ∀ b, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) :
    Epi (K.pullbackUnit hi) := by
  apply Oka.Transfer.epi_of_lifts
  intro U s x hx
  change (K.pullback hi).sectionsOn (fiberTube hi.continuous U) at s
  rcases em (x ∈ range i) with ⟨b,rfl⟩|hn
  · obtain ⟨V,h,hxV,t,ht⟩ := K.exists_extension_pullbackOn hi he.isEmbedding (hd b) hx s
    refine ⟨V,h,hxV,t,?_⟩
    exact (K.pullbackUnit_app hi t).trans ht
  · let V : Opens M := U ⊓ ⟨(range i)ᶜ,he.isClosed_range.isOpen_compl⟩
    have h : V ≤ U := inf_le_left
    refine ⟨V,h,⟨hx,hn⟩,0,?_⟩
    apply Subtype.ext
    funext z
    exact (z.property.2 (mem_range_self z.val)).elim

end LineCocycle

end ComplexGeometry
