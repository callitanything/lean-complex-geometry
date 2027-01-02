module

import ComplexGeometry.Surface.Ruled.DisjointImages
import ComplexGeometry.Surface.Intersection.RankOne.Intersection
import ComplexGeometry.Surface.Ruled.ModifiedFiber
import ComplexGeometry.Surface.Ruled.BaseBetti
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.Kodaira.Secondary.CoverBettiExclusions
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# Ruled models of a two-sheeted cover force vanishing of the first Betti number in rank one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

theorem firstBettiNumber_eq_zero_of_ruled_pair_of_rank_one
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y)
    (m : MinimalModel E Y)
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B]
    {f : m.Space → B} (hf : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere f) :
    firstBettiNumber M = 0 := by
  by_contra hn
  have hb : 0 < firstBettiNumber B := by
    rw [← hf.firstBettiNumber_eq_of_sphere,← m.firstBettiNumber_eq]
    exact lt_of_lt_of_le (pos_of_ne_zero hn) (firstBettiNumber_le_of_compact_localDiffeomorph hp)
  obtain ⟨_,i,hi,he⟩ := m.isModificationOffFinite.exists_rational_fiber hf
  obtain ⟨_,_,hS,hT,hs',ht,hst⟩ := exists_disjoint_hypersurfaces_of_pair hp hs hσ hpair hb
    (hf.1.comp m.holomorphic) (hf.2.1.comp m.surjective) hi he
  exact (inter_nonempty_of_rank_one h hS hT hs' ht).ne_empty hst.inter_eq

end ComplexGeometry
