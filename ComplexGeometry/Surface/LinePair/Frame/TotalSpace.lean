module

import ComplexGeometry.Surface.LinePair.Frame.Smoothness
public import ComplexGeometry.Surface.LinePair.Frame.Columns
public import Mathlib.Geometry.Manifold.Sheaf.Basic
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame

/-!
# Smoothness of the induced maps on total spaces
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle TauCeti ComplexGeometry Module
open scoped ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.Singular
namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] (h : finrank ℂ E = 2) (L : LineCocycle E X ι)
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 320
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle Topology
open Filter Set

attribute [local instance] realPair diffPair

local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ)
local notation "𝕍" => TotalSpace (ℂ × ℂ) (P L)

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem frame_total_smooth (s t : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L))
    (hd : ∀ x, det₂ (val₂ L (s x)) (val₂ L (t x)) = 1) :
    ContMDiff 𝒯 𝒯 ∞
      (fun z : X × ℂ × ℂ ↦
        (⟨z.1, frameEquiv L (s z.1) (t z.1) (hd z.1) z.2⟩ : 𝕍)) := by
  intro x
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_fst, ?_⟩
  have hs (u : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L)) :
      ContMDiffAt 𝒯 𝓘(ℝ,ℂ × ℂ) ∞
        (fun y : X × ℂ × ℂ ↦ coord₂ L x.1 y.1 (u y.1)) x :=
    ((contMDiffAt_section_iff x.1).mp (u.contMDiff x.1)).comp x contMDiffAt_fst
  have hu : ContDiff ℝ ∞ (fun w : (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ) ↦
      w.1.1 • w.2.1 + w.1.2 • w.2.2) := by fun_prop
  have hz : ContMDiffAt 𝒯 𝓘(ℝ,ℂ × ℂ) ∞ Prod.snd x := contMDiffAt_snd
  refine (hu.contMDiff.contMDiffAt.comp x
    (hz.prodMk_space ((hs s).prodMk_space (hs t)))).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y ↦ coord₂_sum L x.1 y.1 (s y.1) (t y.1) y.2

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem frame_total_symm_smooth (s t : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L))
    (hd : ∀ x, det₂ (val₂ L (s x)) (val₂ L (t x)) = 1) :
    ContMDiff 𝒯 𝒯 ∞
      (fun z : 𝕍 ↦
        (z.proj, (frameEquiv L (s z.proj) (t z.proj) (hd z.proj)).symm z.2)) := by
  have hp : ContMDiff 𝒯 𝓘(ℝ,E) ∞ (fun y : 𝕍 ↦ y.proj) :=
    fun x ↦ (contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (x := x) (I := 𝒯))).1
  intro x
  have hc : ContMDiffAt 𝒯 𝓘(ℝ,ℂ × ℂ) ∞ (fun y : 𝕍 ↦ coord₂ L x.proj y.proj y.2) x :=
    (contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (x := x) (I := 𝒯))).2
  have hs (u : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L)) :
      ContMDiffAt 𝒯 𝓘(ℝ,ℂ × ℂ) ∞
        (fun y : 𝕍 ↦ coord₂ L x.proj y.proj (u y.proj)) x :=
    ((contMDiffAt_section_iff x.proj).mp (u.contMDiff x.proj)).comp x (hp x)
  have hd' : ContDiff ℝ ∞ (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ det₂ q.1 q.2) := by
    unfold det₂
    fun_prop
  apply (hp x).prodMk
  refine ((hd'.contMDiff.contMDiffAt.comp x (hc.prodMk_space (hs t))).prodMk_space
    (hd'.contMDiff.contMDiffAt.comp x ((hs s).prodMk_space hc))).congr_of_eventuallyEq ?_
  filter_upwards [(hp.continuous.continuousAt.preimage_mem_nhds
    ((L.domain _).isOpen.mem_nhds (L.mem_domain x.proj)))] with y hy
  exact Prod.ext (det_coord L x.proj y.proj hy _ _).symm (det_coord L x.proj y.proj hy _ _).symm

end ComplexGeometry.SurfaceAnalysis
