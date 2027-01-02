module

import ComplexGeometry.Manifold.FiberBundle.BundleTrivialization
import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyOpen
public import ComplexGeometry.Surface.Inoue.Basic
public import ComplexGeometry.Manifold.FiberBundle.BundleChart
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Surface.Inoue.Upper.Height

/-!
# Local upper half-plane presentations of holomorphic fiber bundles
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [ChartedSpace E X] {F W : Type*} [TopologicalSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace W F] {f : X → B}

/-- A product trivialization over the whole open set and a covering
of the model fiber give a presentation of the open inverse image. -/
theorem HolomorphicBundleChart.exists_upperFamilyCover {U : Opens B}
    (t : HolomorphicBundleChart E ℂ W F f (U : Set B))
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (hF : HasExpandingCover W F) :
    ∃ p : InouePlane × U → fiberTube hf.continuous U,
      IsUpperFamilyCover 𝓘(ℂ, E) (tubeProjection hf.continuous U) p := by
  obtain ⟨H,q,hH,hq,hd⟩ := hF
  have h := IsUpperFamilyCover.product 𝓘(ℂ, W) U hH hq hd
  exact ⟨_, h.transport (t.fiberTubeEquiv hf) (funext (t.tubeProjection_fiberTubeEquiv hf))⟩

theorem IsHolomorphicFiberBundle.isLocallyUpperFamily (h : IsHolomorphicFiberBundle E ℂ W F f)
    (hF : HasExpandingCover W F) :
    IsLocallyUpperFamily 𝓘(ℂ,E) (⟨f,h.1.continuous⟩ : C(X,B)) := by
  apply isLocallyUpperFamily_iff.mpr
  intro b
  obtain ⟨V,hb,⟨t⟩⟩ := h.exists_chart b
  let U : Opens B := ⟨V,t.isOpen⟩
  exact ⟨U,hb,HolomorphicBundleChart.exists_upperFamilyCover (U := U) t h.1 hF⟩

theorem IsHolomorphicFiberBundle.isLocallyUpperFamily_of_inoue
    (h : IsHolomorphicFiberBundle E ℂ W F f) (hF : IsInoueSurface W F) :
    IsLocallyUpperFamily 𝓘(ℂ,E) (⟨f,h.1.continuous⟩ : C(X,B)) :=
  h.isLocallyUpperFamily hF.hasExpandingCover

end ComplexGeometry
