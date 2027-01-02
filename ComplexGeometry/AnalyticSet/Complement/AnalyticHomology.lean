module

import ComplexGeometry.AnalyticSet.Period.AnalyticExtension
import ComplexGeometry.Manifold.Topology.SimplyConnectedOpen
import ComplexGeometry.Topology.Connectedness.TracePaths
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.AnalyticSet.Period.DiscPeriodTest

/-!
# The first homology of the complement of a proper analytic subset

A path whose endpoints belong to the complement can be deformed into
the complement relative to those endpoints. In particular any extension
of a homology character is unique, with arbitrary abelian coefficients.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.IsAnalyticComplement

variable {R : Type*} [AddCommGroup R]

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [PreconnectedSpace X] {U : Opens X} (h : IsAnalyticComplement E F U)

include h

theorem exists_path {x y : U} (γ : Path x.val y.val) :
    ∃ δ : Path x y, (δ.map continuous_subtypeVal).Homotopic γ := by
  have := ChartedSpace.locallyPathConnectedSpace E X
  exact (h.connectedTrace ⟨_, x.property⟩).exists_path
    (exists_simplyConnected_open_of_real_model E) U.isOpen γ

theorem surjective_fundamentalGroup_map (x : U) :
    Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) x) := by
  have := ChartedSpace.locallyPathConnectedSpace E X
  exact (h.connectedTrace ⟨_, x.property⟩).surjective_fundamentalGroup_map
    (exists_simplyConnected_open_of_real_model E) U.isOpen x

variable (hn : (U : Set X).Nonempty)
include hn

theorem surjective_firstHomology_map :
    Surjective (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) := by
  have : ConnectedSpace X := ⟨hn.to_subtype.map Subtype.val⟩
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  exact surjective_firstHomology_map_of_fundamentalGroup
    (h.surjective_fundamentalGroup_map hn.to_subtype.some)

theorem firstBettiNumber_le : firstBettiNumber X ≤ firstBettiNumber U :=
  firstBettiNumber_le_of_surjective_firstHomology (h.surjective_firstHomology_map hn)

theorem injective_restriction (A : Type*) [AddCommGroup A] :
    Injective (fun M : FirstHomology X →+ A ↦
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)))) :=
  injective_firstHomology_precomp A (h.surjective_firstHomology_map hn)

theorem existsUnique_extension [IsManifold 𝓘(ℂ, E) ∞ X]
    {L : FirstHomology U →+ R} (hp : HasPeriodPotential L)
    (hd : ZeroOnPuncturedDiscs 𝓘(ℂ, E) L) :
    ∃! M : FirstHomology X →+ R,
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = L := by
  have : ConnectedSpace X := ⟨hn.to_subtype.map Subtype.val⟩
  obtain ⟨M, _, he⟩ := h.exists_extension hn hp hd
  exact ⟨M, he, fun N hN ↦ h.injective_restriction hn R (hN.trans he.symm)⟩

end ComplexGeometry.IsAnalyticComplement
