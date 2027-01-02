module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.AdjointAlternative
import ComplexGeometry.Surface.LinePair.Section.Smoothness
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame
import ComplexGeometry.Surface.LinePair.Section.Nonzero
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The three types of minimal surfaces of algebraic dimension zero
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  [ConnectedSpace X] {ι κ : Type}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open scoped TauCeti.ComplexManifold

open Bundle TauCeti ComplexGeometry.SurfaceAnalysis.Twist
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
attribute [local instance] realPair diffPair
local notation "D" => 𝓘(ℝ,E)
local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ)

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X] [ConnectedSpace X] in
theorem change_coeff_real (L : LineCocycle E X ι) (u : X → ℂ)
    (h : ∀ y, ContMDiffAt D 𝓘(ℝ,ℂ) ∞ (L.coeff u (L.indexAt y)) y) (x : X) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt D 𝓘(ℝ,ℂ) ∞ (L.coeff u (L.indexAt x)) y := by
  filter_upwards [(L.domain _).isOpen.mem_nhds (L.mem_domain x)] with y hy
  have ho := (L.domain (L.indexAt y)).isOpen.inter (L.domain (L.indexAt x)).isOpen
  have h₀ := (L.regular (L.indexAt y) (L.indexAt x) y
    ⟨L.mem_domain y,hy⟩).contMDiffAt (ho.mem_nhds ⟨L.mem_domain y,hy⟩)
  refine ((contMDiffAt_real h₀).mul (h y)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds (show y ∈ _ from ⟨L.mem_domain y,hy⟩)] with z hz
  exact L.coeff_change u hz.1 hz.2

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X] [ConnectedSpace X] in
private theorem pair_smooth (L : LineCocycle E X ι) (u : ∀ x, P L x)
    (hu : ContMDiff D 𝒯 ∞ (fun x ↦ (⟨x,u x⟩ : TotalSpace (ℂ × ℂ) (P L)))) (x : X) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt D 𝓘(ℝ,ℂ × ℂ) ∞ (fun z ↦ coord₂ L x z (u z)) y := by
  have h (y : X) : ContMDiffAt D 𝓘(ℝ,ℂ × ℂ) ∞ (fun z ↦ coord₂ L y z (u z)) y :=
    (contMDiffAt_section_iff y).mp (hu y)
  have h₀ := change_coeff_real L (fun z ↦ (val₂ L (u z)).1)
    (fun y ↦ (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp_contMDiffAt (h y)) x
  have h₁ := change_coeff_real (L.power (-1)) (fun z ↦ (val₂ L (u z)).2)
    (fun y ↦ (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.comp_contMDiffAt (h y)) x
  filter_upwards [h₀,h₁] with y hy₀ hy₁
  exact hy₀.prodMk_space hy₁

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X] [ConnectedSpace X] in
private theorem raw_of_frame {L : LineCocycle E X ι} (h : HasPairFrame L) :
    ∃ p, RawPair L p := by
  obtain ⟨e,f,hf,he⟩ := h
  let r : Fin 2 → ℂ × ℂ := ![(1,0),(0,1)]
  refine ⟨fun i x ↦ val₂ L (e x (r i)),he,fun x j ↦ ?_⟩
  have hc : ContMDiff D 𝒯 ∞ (fun y ↦ f (y,r j)) :=
    f.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have h' : ContMDiff D 𝒯 ∞
      (fun y ↦ (⟨y,e y (r j)⟩ : TotalSpace (ℂ × ℂ) (P L))) := by
    simpa only [hf] using hc
  exact pair_smooth L (fun y ↦ e y (r j)) h' x

omit [ConnectedSpace X] in
private theorem no_empty_pair (d : finrank ℂ E = 2) {L : LineCocycle E X ι}
    (h : HasPairFrame L) (hs : NoPairSections L) (hp : Adjoint.Perturbed E X) : False := by
  obtain ⟨p,hr⟩ := raw_of_frame h
  obtain ⟨G,hG,h₀,h₁⟩ := hr.rows
  exact rows_nonzero d hp hG h₀ h₁ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

end ComplexGeometry.SurfaceAnalysis

open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  [ConnectedSpace X] {ι κ : Type}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

theorem IsMinimalSurface.classification_of_algebraicDimension_zero (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0) :
    IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X := by
  rcases classification_or_perturbed hm ha with h|⟨Y,t,c,hT,hM,hC,hN,p,m,κ,B,hp,hb,hz,hF,he,hd⟩
  · exact h
  exact (no_empty_pair hm.dimension hF he hd).elim

end ComplexGeometry
