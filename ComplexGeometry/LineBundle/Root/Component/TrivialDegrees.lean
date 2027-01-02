module

import ComplexGeometry.Fibration.BaseChange.Tube.TubeSupportedPower
import ComplexGeometry.Fibration.DirectImage.Frame.RegularTrivialFrame
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Extending fiberwise triviality across a multiple fiber on a root cover
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] [T2Space B] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hc : ∀ a, IsConnected (p ⁻¹' {a}))
  {m : ℤ} (ht : ∀ a : B, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    ((canonicalLine E X).power m).IsTrivialOnRegularFiber e hp a hd)

include ht hpr hc in
theorem exists_open_trivialDegrees_of_root (b : B)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) :
    ∃ O : Opens B, b ∈ O ∧
      ∀ (U : Opens B), b ∈ U → U ≤ O → IsConnected (U : Set B) →
        (U : Set B) ⊆ (chartAt ℂ b).source →
        (∀ z, p z ∈ U → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) →
        ∀ D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)),
          D.IsReduced → m ∈ trivialDegrees E D.Cover := by
  let L := (canonicalLine E X).power m
  obtain ⟨O, hbO, s, _, hnonzero⟩ :=
    LineCocycle.exists_directFrame_ne_zero_of_regular_trivial e hp hpr
      (L := L) (fun a hd ↦ ⟨hc a, ht a hd⟩) b
  refine ⟨O, hbO, ?_⟩
  intro U hbU hUO hU hchart hreg D hD
  let u := L.restrictSections (fiberTube_mono hp.continuous hUO) s
  apply D.mem_trivialDegrees_of_tube_section hp hpr hc ⟨b, hbU⟩ hU hchart hi hD u
  intro y hy
  change s.val (Opens.inclusion (fiberTube_mono hp.continuous hUO) y) ≠ 0
  apply hnonzero
  intro x hx
  apply hreg x
  · rw [hx]
    exact y.property
  · rw [hx]
    exact hy

end ComplexGeometry
