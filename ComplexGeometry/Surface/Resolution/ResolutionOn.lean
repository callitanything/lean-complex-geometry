module

public import ComplexGeometry.Divisor.Multiplicity.SmoothSupportAt
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Resolving the support over a prescribed subset by finitely many point blow-ups
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open PointBlowup
universe u

namespace LineCocycle

/-- The successive centers must lie above the prescribed set, at
points where the current support is not smooth. In particular repeated
smooth components by themselves never force a blow-up. -/
inductive HasSmoothStrictTransformOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (e : E ≃L[ℂ] ℂ × ℂ) :
    {X : Type} → [TopologicalSpace X] → [ChartedSpace E X] → [IsManifold 𝓘(ℂ,E) ∞ X] →
      [T2Space X] → {ι : Type u} → {L : LineCocycle E X ι} → L.sections → Set X → Prop where
  | smooth {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
      [T2Space X] {ι : Type u} {L : LineCocycle E X ι} {s : L.sections} {K : Set X}
      (h : ∀ x ∈ K, HasSmoothSupportAt s x) : HasSmoothStrictTransformOn e s K
  | step {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
      [T2Space X] {ι : Type u} {L : LineCocycle E X ι} {s : L.sections} {K : Set X}
      (a : X) (ha : a ∈ K) (hn : ¬ HasSmoothSupportAt s a)
      (hs : L.multiplicityAt s a ≠ ⊤) (hm : 2 ≤ (L.multiplicityAt s a).toNat)
      (tail : HasSmoothStrictTransformOn e (strictTransform e a s hs) (blowdown e a ⁻¹' K)) :
      HasSmoothStrictTransformOn e s K

end LineCocycle

end ComplexGeometry
