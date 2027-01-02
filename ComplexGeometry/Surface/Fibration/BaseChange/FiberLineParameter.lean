module

import ComplexGeometry.Sheaf.Module.Scalar.StalkLinearEquation
public import ComplexGeometry.Algebra.LocalRing.ParameterAction
public import ComplexGeometry.Curve.Point.Kernel
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
import ComplexGeometry.Fibration.Parameter.FiberParameterGerm
import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Changing the source of the fiber ideal map on a higher image stalk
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

local notation "s" => fiberDivisorSection hp b
local notation "P" => LineCocycle.pullback (CurveDivisor.line (CurveDivisor.point b)) hp
local notation "g" => LineCocycle.Hom.moduleMap (contractSection s K)
local notation "R" => higherDirectImage hp K.moduleSheaf

theorem exists_fiberLineStalkEquiv (q : ℕ) :
    ∃ σ : moduleStalk (R q) b ≃ₗ[ℂ]
        moduleStalk (higherDirectImage hp (LineCocycle.homLine P K).moduleSheaf q) b,
      (moduleStalkMap b (higherDirectImageMap hp q g)).comp σ.toLinearMap =
        parameterAction ℂ (moduleStalk (R q) b) (parameter b) := by
  have hb : b ∈ (CurveDivisor.line (CurveDivisor.point b)).domain b :=
    CurveDivisor.mem_domain (CurveDivisor.point b) b
  obtain ⟨e,he⟩ := exists_fiberLineImageEquation hp b K le_rfl q
  obtain ⟨σ,hσ⟩ := OpenImage.exists_stalkEquiv_of_equation _ hb _ e he
  refine ⟨σ,LinearMap.ext fun v ↦ ?_⟩
  change moduleStalkMap b (higherDirectImageMap hp q g) (σ v) = parameter b • v
  rw [hσ, ofOpen_fiberParameter b le_rfl hb]

end ComplexGeometry
