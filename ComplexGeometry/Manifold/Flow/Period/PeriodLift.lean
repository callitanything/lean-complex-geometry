module

import ComplexGeometry.Manifold.Flow.Period.RegularFlowDiscriminant
import ComplexGeometry.Manifold.Flow.Global.RegularFiberFlow
import ComplexGeometry.Manifold.VectorField.RelatedVelocity
public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction

/-!
# Equality of return lattices along a map injective on the source fiber
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} {V : X → E} {F : ℂ → X → X} {U : Set B}
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hF : IsEntireFiberFlow p V U F)
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hn : ∀ x, p x ∈ U → V x ≠ 0) (hc : ∀ c ∈ U, IsPreconnected (p ⁻¹' {c}))

include e hp hF hd hn hc

variable {Y C : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {q : Y → X} {u : Y → C} {W : Y → E} {G : ℂ → Y → Y}

/-- The projection need only be injective on the chosen lifted fiber.
Completeness and uniqueness identify the projected and original orbits. -/
theorem timePeriods_eq_of_lift [T2Space X] (ho : IsOpen U)
    (hv : ∀ x, p x ∈ U → IsHolomorphicVectorFieldAt V x)
    (ht : ∀ x, p x ∈ U → modelDifferential E ℂ p x (V x) = 0)
    (hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ u) (hG : IsEntireFiberFlow u W univ G)
    (hd' : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) u y))
    (hn' : ∀ y, W y ≠ 0) (hc' : ∀ c, IsPreconnected (u ⁻¹' {c}))
    (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ q)
    (hr : ∀ y, modelDifferential E E q y (W y) = V (q y))
    {y : Y} (hy : p (q y) ∈ U) (hi : InjOn q (u ⁻¹' {u y})) :
    timePeriods p F (p (q y)) = timePeriods u G (u y) := by
  have hy' : u y ∈ (univ : Set C) := mem_univ _
  have he : (fun t ↦ F t (q y)) = q ∘ (fun t ↦ G t y) := by
    apply eq_of_regular_trajectory e hp ho hd hv ht hn (hF.trajectory hy)
      ((hG.trajectory hy').map hq hr) (hF.mem hy)
    rw [comp_apply,hG.initial hy',hF.initial hy]
  ext z
  rw [hF.mem_timePeriods_iff_return e hp hd hn hc hy z,
    hG.mem_timePeriods_iff_return e hu (fun x _ ↦ hd' x) (fun x _ ↦ hn' x)
      (fun c _ ↦ hc' c) hy' z]
  have h : F z (q y) = q (G z y) := congrFun he z
  rw [h]
  exact ⟨fun hh ↦ hi (hG.projection hy' z) rfl hh,fun hh ↦ congrArg q hh⟩

end ComplexGeometry.IsEntireFiberFlow
