module

public import ComplexGeometry.AnalyticSet.Regular.RegularDensity
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
import ComplexGeometry.AnalyticSet.Remmert
public import ComplexGeometry.AnalyticSet.Basic
public import ComplexGeometry.Topology.Connectedness.ConnectedTrace
import ComplexGeometry.AnalyticSet.AnalyticRank

/-!
# The regular locus as an analytic complement

Take the image of the critical set by Remmert's theorem. Its
complement is dense by Sard's theorem, and so is the inverse image
of the complement for a surjection with connected source.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] [T2Space B]
  {f : X → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap f)

include hf in
theorem isAnalyticSubset_criticalValues_of_properOn
    (h : IsProperMap (fun x : {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)} ↦ f x.val)) :
    IsAnalyticSubset F (f '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)}) :=
  (isAnalyticSubset_criticalPoints hf).image_of_properOn hf h

theorem isAnalyticSubset_compl_regularValueLocus :
    IsAnalyticSubset F ((regularValueLocus hf hp : Set B)ᶜ : Set B) := by
  change IsAnalyticSubset F (_ᶜᶜ : Set B)
  rw [compl_compl]
  exact (isAnalyticSubset_criticalPoints hf).image hf hp

theorem isAnalyticSubset_compl_regularTube :
    IsAnalyticSubset E ((fiberTube hf.continuous (regularValueLocus hf hp) : Set X)ᶜ : Set X) :=
  (isAnalyticSubset_compl_regularValueLocus hf hp).preimage hf

variable [PreconnectedSpace X] (hs : Surjective f)

include hs

theorem hasConnectedTrace_regularValueLocus [Nonempty B] :
    HasConnectedTrace (regularValueLocus hf hp : Set B) := by
  let := hs.denseRange.preconnectedSpace hf.continuous
  exact (isAnalyticSubset_compl_regularValueLocus hf hp).isAnalyticComplement.connectedTrace
    (dense_regularValueLocus hf hp).nonempty

omit [PreconnectedSpace X] [T2Space X] in
theorem nonempty_regularTube [Nonempty B] :
    (fiberTube hf.continuous (regularValueLocus hf hp) : Set X).Nonempty := by
  obtain ⟨b,hb⟩ := (dense_regularValueLocus hf hp).nonempty
  obtain ⟨x,rfl⟩ := hs b
  exact ⟨x,hb⟩

theorem dense_regularTube [Nonempty B] :
    Dense (fiberTube hf.continuous (regularValueLocus hf hp) : Set X) :=
  (isAnalyticSubset_compl_regularTube hf hp).isAnalyticComplement.dense
    (nonempty_regularTube hf hp hs)

theorem pathConnectedSpace_regularTube [Nonempty B] :
    PathConnectedSpace (fiberTube hf.continuous (regularValueLocus hf hp)) :=
  (isAnalyticSubset_compl_regularTube hf hp).isAnalyticComplement.pathConnected
    (nonempty_regularTube hf hp hs)

end ComplexGeometry
