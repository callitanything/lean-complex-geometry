module

import ComplexGeometry.Surface.Adjunction.AdjunctionGenus
import ComplexGeometry.Manifold.Embedding.EmbeddingLift
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Compactness.Paracompact

/-!
# Smooth compact curves on a surface with vanishing second Betti number

The ambient surface may be noncompact. Every smooth compact connected
curve has genus one and is disjoint from each different such curve.
-/

public section

open Function Set TauCeti Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [ParacompactSpace M]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → M}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]
  (hd : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))
variable (hdim : finrank ℂ E = 2) (h : bettiNumber M 2 = 0)

include hi hd hdim h

theorem curveGenus_eq_one_of_embedding (he : Topology.IsEmbedding i) :
    curveGenus B = 1 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [hdim, finrank_prod])
  have C := isSmoothHypersurface_of_closedEmbedding e hi
    (hi.continuous.isClosedEmbedding he.injective) hd
  exact C.curveGenus_eq_one_of_bettiNumber_eq_zero hi hd h

theorem disjoint_of_ne_range_of_bettiNumber_eq_zero
    {D : Type} [TopologicalSpace D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
    [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] {j : D → M}
    (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hej : Topology.IsEmbedding j)
    (hdj : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j x)) (hn : range i ≠ range j) :
    Disjoint (range i) (range j) := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [hdim, finrank_prod])
  have D' := isSmoothHypersurface_of_closedEmbedding e hj
    (hj.continuous.isClosedEmbedding hej.injective) hdj
  have ns : ¬ range i ⊆ range j := fun hs ↦
    hn (range_eq_of_subset_immersion hj hej hdj hi hd hs)
  exact (D'.disjoint_of_bettiNumber_eq_zero hi ns h).symm

end ComplexGeometry
