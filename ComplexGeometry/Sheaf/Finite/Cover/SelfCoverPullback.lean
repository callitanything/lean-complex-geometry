module

import ComplexGeometry.Sheaf.Finite.Cover.CompactCoverTrace
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
import ComplexGeometry.Sheaf.Coherent.CartanSerre
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Maps agreeing after a finite self-cover have the same pullback in degree one
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {Y X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace F X]

theorem holomorphicFirstPullback_eq_of_selfCover {p : Y → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) {f g : X → Y}
    (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f) (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ g)
    (he : p ∘ f = p ∘ g) (x : holomorphicCohomology E Y 1) :
    holomorphicCohomologyPullback hf 1 x = holomorphicCohomologyPullback hg 1 x := by
  let : FiniteDimensional ℂ (holomorphicCohomology E Y 1) :=
    (isCoherent_structureSheaf (E := E) (M := Y)).finiteDimensional_cohomology 1
  have hsur : Surjective (holomorphicCohomologyPullback hp.contMDiff 1) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
      (injective_holomorphicFirstPullback_of_compact_localDiffeomorph hp)
  obtain ⟨z, rfl⟩ := hsur x
  rw [← holomorphicCohomologyPullback_comp hp.contMDiff hf,
    ← holomorphicCohomologyPullback_comp hp.contMDiff hg]
  simp only [he]

end ComplexGeometry
