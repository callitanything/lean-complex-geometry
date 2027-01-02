module

import ComplexGeometry.LineBundle.Root.Component.OrderFiber
import ComplexGeometry.LineBundle.Root.Presentation.PresentationIso
import ComplexGeometry.Fibration.Curve.OpenCurveParameter
import ComplexGeometry.Manifold.Chart.SimplyConnectedChart
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Surface.Residue.Evaluation.TubeComponents
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Curve.Chart.SingleParameter
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# Nonzero sections along the support of a multiple fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

include hpr hc in
theorem multiplicity_dvd_of_isSectionAlong {k : ℕ} {w : X → ℂ}
    (hw : (D.primitiveLine.power k).IsSectionAlong (p ⁻¹' {b}) w)
    (h : ∃ x ∈ p ⁻¹' {b}, w x ≠ 0) : D.multiplicity ∣ k := by
  obtain ⟨U,hb,hU,hsc⟩ := exists_simplyConnected_open
    (CurveDivisor.domain (point b) b).isOpen (CurveDivisor.mem_domain _ b)
  have hu : (U : Set B) ⊆ (chartAt ℂ b).source := fun _ hz ↦ (hU hz).1
  let : Infinite U := infinite_curve U
  let W := fiberTube hp.continuous U
  let q := tubeProjection hp.continuous U
  let : ConnectedSpace W :=
    connectedSpace_fiberTube hp.continuous hpr hc (isConnected_iff_connectedSpace.mpr inferInstance)
  obtain ⟨t,-,ht⟩ := exists_singleParameter_on hb hu
  have ht' : Topology.IsOpenEmbedding (t : U → ℂ) := by
    rw [show (t : U → ℂ) = _ from funext ht]
    exact isOpenEmbedding_curveParameter hu
  let T := holomorphicPullback (contMDiff_tubeProjection hp U) t
  obtain ⟨e,he⟩ := D.exists_primitiveParameterIso hp b hU ht
  have hn := D.multiplicity_pos (connected_fiber_support hp b (hc b)).nonempty
  let R : RootPresentation E ((t : U → ℂ) ∘ q) := RootPresentation.ofIso T
    (D.primitiveLine.toOpen W D.primitiveSection) e he hn
  let c : U := ⟨b,hb⟩
  have ht0 : t c = 0 := (ht c).trans (curveParameter_self b)
  refine R.dvd_of_isSectionAlong_fiber (contMDiff_tubeProjection hp U) c
    (isProperMap_tubeProjection hp.continuous hpr U)
    (fun z ↦ isConnected_fiber_tubeProjection hp.continuous z (hc z.val)) ht' ht0
    (w := w ∘ Subtype.val) ?_ ?_
  · exact (hw.pullback (contMDiff_subtypeVal (U := W))).mono
      (fun _ hx ↦ congrArg Subtype.val (show q _ = c from hx))
  · obtain ⟨x,hx,hx'⟩ := h
    have hxW : x ∈ W := show p x ∈ U from (show p x = b from hx).symm ▸ hb
    exact ⟨⟨x,hxW⟩,Subtype.ext hx,hx'⟩

include hpr hc in
theorem multiplicity_dvd_of_frame_along {k : ℤ} {w : X → ℂ}
    (hw : (D.primitiveLine.power k).IsSectionAlong (p ⁻¹' {b}) w)
    (h : ∀ x ∈ p ⁻¹' {b}, w x ≠ 0) : (D.multiplicity : ℤ) ∣ k := by
  obtain ⟨x,hx⟩ := (hc b).nonempty
  cases k with
  | ofNat k =>
    exact Int.natCast_dvd_natCast.mpr
      (D.multiplicity_dvd_of_isSectionAlong hp b hpr hc (k := k) hw ⟨x,hx,h x hx⟩)
  | negSucc k =>
    have hv := hw.inv h
    rw [Int.negSucc_eq,power_power,mul_neg_one,neg_neg,← Nat.cast_succ] at hv
    rw [Int.negSucc_eq,dvd_neg,← Nat.cast_succ,Int.natCast_dvd_natCast]
    exact D.multiplicity_dvd_of_isSectionAlong hp b hpr hc hv ⟨x,hx,inv_ne_zero (h x hx)⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
