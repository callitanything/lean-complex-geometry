module

import ComplexGeometry.Surface.Adjunction.SmoothCurveEuler
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup

/-!
# Surface Riemann–Roch for integral combinations of smooth curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} {ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  (L : LineCocycle E X ι) (K : LineCocycle E X κ)

variable {α : Type*} [Fintype α] {B : α → Type}
  [∀ a, TopologicalSpace (B a)] [∀ a, ChartedSpace ℂ (B a)]
  [∀ a, IsManifold 𝓘(ℂ) ∞ (B a)] [∀ a, T2Space (B a)]
  [∀ a, CompactSpace (B a)] [∀ a, ConnectedSpace (B a)]
  {i : ∀ a, B a → X} (hi : ∀ a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (i a))
  (he : ∀ a, Topology.IsEmbedding (i a))
  (hd : ∀ a b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (i a) b))
  (D : ∀ a, IsSmoothHypersurface ℂ E (range (i a))) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (m : α → ℤ)

include hi he hd

theorem mem_riemannRochSubgroup_of_curves :
    (∏ a, ((D a).line).picardClass ^ m a) ∈ PicardGroup.riemannRochSubgroup h := by
  apply Subgroup.prod_mem
  intro a _
  exact Subgroup.zpow_mem _ (((D a).isDefiningSection).mem_riemannRochSubgroup h
    (hi a) (he a) (hd a)) _

theorem LineCocycle.surfaceRiemannRoch_of_curves
    (hL : L.picardClass = ∏ a, ((D a).line).picardClass ^ m a) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber h L - (canonicalLine E X).intersectionNumber h L := by
  apply L.surfaceRiemannRoch_of_mem h
  rw [hL]
  exact mem_riemannRochSubgroup_of_curves h hi he hd D m

end ComplexGeometry
