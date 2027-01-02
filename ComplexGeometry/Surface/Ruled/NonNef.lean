module

import ComplexGeometry.Surface.Intersection.RankOne.Fibration
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Ruled.Bundle

/-!
# The rational bundle alternative for a minimal surface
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

/-- Starting from a negative canonical degree, the fibration case gives
a holomorphic bundle on a compact connected curve. -/
theorem rational_bundle_or_rank_one_or_excess (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases rational_fibers_or_rank_one_or_excess hm hn with
    ⟨B,t,c,m,h,k,v,n,p,hp,_,hpr,_,hd,hf⟩ | he
  · refine Or.inl ⟨B,t,c,m,h,k,v,n,p,
      isHolomorphicFiberBundle_of_rational_fibers hp hpr hd ?_ d⟩
    intro b
    obtain ⟨_,_,_,i,hi,hr,_⟩ := hf b
    exact ⟨i,hi,hr⟩
  exact Or.inr he

end ComplexGeometry
