module

import ComplexGeometry.AnalyticSet.AnalyticOpen
import ComplexGeometry.AnalyticSet.AnalyticOperations
public import Mathlib.Topology.Maps.Proper.Basic
import ComplexGeometry.Manifold.Open.ProperRestriction
import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
import Oka.RemmertSupport
public import ComplexGeometry.AnalyticSet.Basic
import ComplexGeometry.Manifold.Chart.ChartCovers

/-!
# Remmert's proper mapping theorem for analytic subsets of complex manifolds

Localize over a second countable open set in the target. Only the part
of the source analytic set above this open set has to lie in the chosen
second countable open submanifold. Properness on the subset suffices.
-/

public section

open Function Set TopologicalSpace Oka
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N] [T2Space N]
  {f : M → N} {S : Set M}

private theorem image_on_countable_manifold [SecondCountableTopology M]
    [SecondCountableTopology N] (h : IsAnalyticSubset E S)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap (fun x : S ↦ f x.val)) :
    IsAnalyticSubset F (f '' S) := by
  let := ChartedSpace.locallyCompactSpace E M
  let := ChartedSpace.locallyCompactSpace F N
  exact Grauert.remmert_on_subset (holomorphicFunctionsMap hf)
    (holomorphicFunctions_atlas E M) (holomorphicFunctions_atlas F N) h hp

/-- The image of an analytic subset under a holomorphic map proper on that subset. -/
theorem IsAnalyticSubset.image_of_properOn (h : IsAnalyticSubset E S)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap (fun x : S ↦ f x.val)) :
    IsAnalyticSubset F (f '' S) := by
  let := ChartedSpace.locallyCompactSpace F N
  apply isAnalyticSubset_of_onOpen
  intro p
  obtain ⟨V,_,hpV,hV⟩ := exists_secondCountable_open F (show p ∈ (⊤ : Opens N) from trivial)
  let := V.isOpen.locallyCompactSpace
  have hv : IsSigmaCompact (V : Set N) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  let D : Opens M := ⟨_, V.isOpen.preimage hf.continuous⟩
  obtain ⟨U,i,hU,hu⟩ := exists_secondCountable_neighborhood E
    (isSigmaCompact_inter_preimage hp hv).isLindelof (U := D) inter_subset_right
  have hi : MapsTo f U V := i
  let g : U → V := hi.restrict f U V
  have hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff V g).mp (hf.comp contMDiff_subtypeVal)
  refine ⟨V,hpV,?_⟩
  convert image_on_countable_manifold (h.onOpen U) hg
    (isProperMap_restrict_set hf.continuous hp hi hU) using 1
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨⟨x,hU ⟨hx,show f x ∈ V from he.symm ▸ y.2⟩⟩,hx,Subtype.ext he⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,rfl⟩

theorem IsAnalyticSubset.image (h : IsAnalyticSubset E S)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap f) : IsAnalyticSubset F (f '' S) :=
  h.image_of_properOn hf (hp.comp h.isClosed.isProperMap_subtypeVal)

theorem isAnalyticSubset_range (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap f) :
    IsAnalyticSubset F (range f) := by
  rw [← image_univ]
  exact isAnalyticSubset_univ.image hf hp

end ComplexGeometry
