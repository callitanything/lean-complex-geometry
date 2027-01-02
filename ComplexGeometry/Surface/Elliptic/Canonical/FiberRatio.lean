module

import ComplexGeometry.Surface.Elliptic.Canonical.FiberCoefficient
import ComplexGeometry.Surface.Elliptic.Adjunction.SmoothFiberRatio
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Canonical.GeometricRatio

/-!
# The evaluation ratio at every fiber, including a singular multiple fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)
  [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [PreconnectedSpace X] [Nontrivial B] (hm : IsRelativelyMinimal E p)
  {S : Set B} (hS : S.Finite)
  {u : (A.pullback hp).Hom (canonicalLine E X)}
  (h : ∀ x, p x ∉ S → u.val x ≠ 0)
  (hc : ∀ z, IsConnected (p ⁻¹' {z})) [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

include hm hS h hc d in
theorem ratio_and_factor_of_vertical {q : ℚ} (hq : HasFiberRatioAt hp u b q) (h₁ : q < 1) :
    q = 1 - (D.multiplicity : ℚ)⁻¹ ∧
    ∃ f : (D.primitiveLine.power (↑(D.multiplicity-1 : ℕ))).Hom
      ((A.pullback hp).homLine (canonicalLine E X)),
      f.mapSections (D.primitiveLine.powSection D.primitiveSection (D.multiplicity-1)) = u ∧
      ∀ x, f.val x = 0 → p x ∈ S \ {b} := by
  have hs : Surjective p := fun z ↦ (hc z).nonempty
  obtain ⟨_,n,hn,hq',f,he,hf⟩ := D.exists_geometric_coefficient hp b A d hs hm hS h (hc b) hq h₁
  have hnon : ∀ x, p x = b → f.val x ≠ 0 := fun x hx hz ↦ (hf x hz).2 hx
  exact D.ratio_and_factor_of_succ hp b A hq' he hf
    (D.coefficient_of_fiber_factor hp b hc d A hnon hm hn)

end LineCocycle.IsCompactDivisor

end ComplexGeometry
