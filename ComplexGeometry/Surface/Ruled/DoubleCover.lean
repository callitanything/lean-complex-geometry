module

import ComplexGeometry.Surface.Intersection.RankOne.Pullback
import ComplexGeometry.Surface.Ruled.Congruence
import ComplexGeometry.Manifold.Canonical.Descent.CoverInvariance
import ComplexGeometry.Manifold.Meromorphic.CoverDimension
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Intersection.RankOne.Congruence
import ComplexGeometry.Surface.Intersection.RankOne.Structure

/-!
# Small second Betti number and rulings on unramified double covers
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

/-- If both top cohomology comparisons hold, the minimal model of the
double cover carries a holomorphic projective line bundle. -/
theorem rational_bundle_of_double_cover_or_excess
    (ha : algebraicDimension E M = 2) (hk : kodairaDimension E M = ⊥)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    (hc : ∀ x, Nat.card {y : Y // p y = x} = 2)
    (hb : (bettiNumber Y 2).toNat < 8) (m : MinimalModel E Y) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases subsingleton_holomorphic_two_or_excess_of_rank_one h with h₂ | hu
  · rcases rank_one_congruence_or_excess ha h with ⟨_,h₀,he⟩ | hu
    · have hf := canonicalSquare_cover_of_rank_one ha h₂ h.1 h.2.2 hp (by decide : 0 < 2) hc
      have hc' : canonicalSquare Y d = 2 * canonicalSquare M d := by norm_num at hf; exact hf
      have hm := m.rational_bundle_of_congruence_or_excess
        ((algebraicDimension_eq_of_compact_localDiffeomorph hp).trans ha)
        ((kodairaDimension_eq_of_compact_localDiffeomorph hp).trans hk)
        (show 0 < canonicalSquare Y d by omega) (by omega) hb
      exact hm.imp_right Or.inr
    exact Or.inr (Or.inl hu)
  exact Or.inr (Or.inl hu)

end ComplexGeometry
