module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineRestriction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The boundary after restriction to a Cartier fiber in arbitrary degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Module LineCocycle holomorphicGerms
open scoped moduleStalk

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})

local notation "s" => fiberDivisorSection hp b
local notation "P" => LineCocycle.pullback (CurveDivisor.line (CurveDivisor.point b)) hp
local notation "g" => LineCocycle.Hom.moduleMap (contractSection s K)

/-- The connecting map followed only by passage to the stalk on the base.
Its target retains the twist by the ideal of the fiber. -/
def fiberLineBoundary (q : ℕ) :
    moduleCohomology (divisorModule s K) q →ₗ[ℂ]
      moduleStalk (higherDirectImage hp (LineCocycle.homLine P K).moduleSheaf (q+1)) b :=
  (moduleStalkMap b (higherDirectImageδ hp (shortExact_divisorSequence K hd) q)).comp
    (imageGermEquivOfFiber hp (subsingleton_fiberLine_off hp b K) q).toLinearMap

theorem exact_fiberLineRestriction_boundary (q : ℕ) :
    Function.Exact (fiberLineRestriction hp b K q) (fiberLineBoundary hp b K hd q) := by
  let e := imageGermEquivOfFiber hp (subsingleton_fiberLine_off hp b K) q
  intro z
  have he := higherDirectImageMap_exact_δ hp (shortExact_divisorSequence K hd) q b (e z)
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,(e.symm.injective.eq_iff.mpr hv).trans (e.symm_apply_apply z)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v,(e.apply_symm_apply _).symm⟩

theorem exact_fiberLineBoundary (q : ℕ) :
    Function.Exact (fiberLineBoundary hp b K hd q)
      (moduleStalkMap b (higherDirectImageMap hp (q+1) g)) := by
  let e := imageGermEquivOfFiber hp (subsingleton_fiberLine_off hp b K) q
  intro z
  have he := higherDirectImageδ_exact hp (shortExact_divisorSequence K hd) q b z
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := e.surjective v
    exact ⟨u,hv⟩
  · rintro ⟨u,hu⟩
    exact ⟨e u,hu⟩

end ComplexGeometry
