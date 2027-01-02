module

import ComplexGeometry.Surface.Residue.Horizontal.ComponentBoxes
import ComplexGeometry.AnalyticSet.Component.ComponentsOnOpen
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalUnion
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalCurve
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTubeDisc
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Horizontal curves with arbitrarily many points on every component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

open scoped Function

variable [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (h : IsAnalyticHypersurface E (p ⁻¹' {b})) (hk : IsCompact (p ⁻¹' {b}))
  (hr : x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b})) {Z : Set X}
  (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite) (hx : x ∉ Z)
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ)

include h hk hr hz hf hx e in
theorem exists_marked_horizontal_curves :
    ∃ (H : HorizontalBox E p b x) (V : Opens B), b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V → ∀ n : ℕ,
        ∃ D : Set (fiberTube hp.continuous U),
          IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D ∧
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ H.discOn hp.continuous U (H.chart x).1 ⊆ D ∧
          ∀ C : ↥(analyticComponents E (tubeProjection hp.continuous U ⁻¹' {⟨b,hb⟩})),
            ∃ f : Fin n → fiberTube hp.continuous U, Injective f ∧ ∀ r, f r ∈ C.val ∧ f r ∈ D := by
  have d : Module.finrank ℂ E = 2 := by rw [e.finrank_eq,Module.finrank_prod]; simp
  let : Finite ↥(analyticComponents E (p ⁻¹' {b})) := (h.finite_analyticComponents hk).to_subtype
  obtain ⟨a,A,⟨j,rfl⟩,hd,hc⟩ := exists_component_boxes h hk hr hz hf hx hp.continuous d
  obtain ⟨V,hb,hV⟩ := HorizontalBox.exists_baseOpen A hp.continuous
  refine ⟨A j,V,hb,fun U hu hUV n ↦ ?_⟩
  obtain ⟨D,hD,hs,ht⟩ := HorizontalBox.exists_curve_of_disjoint A hd hp e U hu
    (fun i ↦ hUV.trans (hV i)) n
  refine ⟨D,hD,hs.trans (preimage_mono (iUnion_subset fun i ↦ (hc i).1)),(ht j).1,fun C ↦ ?_⟩
  have hin : p ⁻¹' {b} ⊆ fiberTube hp.continuous U :=
    fun y hy ↦ show p y ∈ U by rw [show p y = b from hy]; exact hu
  have heq : tubeProjection hp.continuous U ⁻¹' {⟨b,hu⟩} =
      (Subtype.val : fiberTube hp.continuous U → X) ⁻¹' (p ⁻¹' {b}) :=
    Set.ext fun _ ↦ ⟨fun he ↦ congrArg Subtype.val he,fun he ↦ Subtype.ext he⟩
  obtain ⟨C,hC⟩ := C
  rw [heq,h.analyticComponents_onOpen hk hin] at hC
  obtain ⟨i,hi⟩ := hC
  obtain ⟨f,hf',hm⟩ := (ht i).2
  refine ⟨f,hf',fun r ↦ ⟨?_,(hm r).2.2⟩⟩
  change f r ∈ C
  rw [← hi]
  exact (hc i).2 ⟨(hm r).2.1,(hm r).1⟩

end ComplexGeometry
