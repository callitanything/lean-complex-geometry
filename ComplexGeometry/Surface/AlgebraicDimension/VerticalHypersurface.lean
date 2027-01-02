module

import ComplexGeometry.Surface.AlgebraicDimension.One.RelativeMinimality
import ComplexGeometry.Surface.AlgebraicDimension.One.EllipticFactor
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Finiteness of the image of any hypersurface in low algebraic dimension
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} {S : Set X}

theorem IsEllipticFibration.finite_image_hypersurface [CompactSpace B] [ConnectedSpace B]
    (f : IsEllipticFibration E p) (ha : algebraicDimension E X ≤ 1)
    (hS : IsAnalyticHypersurface E S) : (p '' S).Finite := by
  have hf := hS.finite_analyticComponents hS.isAnalyticSubset.isClosed.isCompact
  have hfin : (⋃ T ∈ analyticComponents E S, p '' T).Finite := by
    apply hf.biUnion
    intro T hT
    obtain ⟨x,hx⟩ := hT.1.1.nonempty
    have h := f.vertical_of_algebraicDimension_le_one ha (hS.component hT) hT.1.1 hx
    exact (finite_singleton (p x)).subset (Set.image_subset_iff.mpr h)
  simpa only [← image_iUnion,hS.iUnion_analyticComponents] using hfin

theorem finite_image_hypersurface_of_algebraicDimension_le_one
    (d : Module.finrank ℂ E = 2) (ha : algebraicDimension E X ≤ 1)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (hS : IsAnalyticHypersurface E S) :
    (p '' S).Finite := by
  obtain ⟨C,t,a,m,hc,hk,hh,hn,q,r,f,-,he,-⟩ :=
    exists_elliptic_factor_of_algebraicDimension_le_one d ha hp hs
  rw [← he,image_comp]
  exact (f.finite_image_hypersurface ha hS).image r

end ComplexGeometry
