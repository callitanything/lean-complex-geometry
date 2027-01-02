module

import ComplexGeometry.Curve.LinearSeries.SeparatingPair
import ComplexGeometry.LineBundle.Meromorphic.PencilSpecialization
import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Vertical irreducible sets on surfaces of algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (ha : algebraicDimension E X ≤ 1)

include hp ha

/-- Individual restrictions need only be proportional on one reduced
irreducible set. The corresponding fiber may be singular or disconnected. -/
theorem proportional_on_fiber_of_algebraicDimension_le_one
    (hs : ∃ y, p y ≠ b) {Z : Set X} (hZ : IsIrreducibleAnalyticSubset E Z)
    (hz : ∀ x ∈ Z, p x = b) {κ : Type*} {K : LineCocycle E X κ}
    {v : K.sections} (hv : ∃ x ∈ Z, v.val x ≠ 0) (u : K.sections) :
    ∃ c : ℂ, ∀ x ∈ Z, u.val x = c * v.val x := by
  obtain ⟨x,hc⟩ := hs
  obtain ⟨L,r,t,hr,hrc,ht⟩ := exists_separating_sections_curve hc.symm
  have hn : L.pullbackSections hp r ≠ 0 := by
    intro he
    apply hrc
    rw [← L.pullbackSections_apply hp r x, he]
    rfl
  obtain ⟨x,hx,hvx⟩ := hv
  refine proportional_on_pencil_member (s := L.pullbackSections hp r)
    (t := L.pullbackSections hp t) ha hn hZ ?_ ⟨x,hx,?_⟩ ⟨x,hx,hvx⟩ u
  · intro y hy
    rw [L.pullbackSections_apply, hz y hy, hr]
  · rw [L.pullbackSections_apply, hz x hx]
    exact ht

end ComplexGeometry
