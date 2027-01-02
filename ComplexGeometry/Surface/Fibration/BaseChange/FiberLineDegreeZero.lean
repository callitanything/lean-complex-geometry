module

import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineParameter
import ComplexGeometry.Sheaf.DirectImage.Projection.ZeroImageInjection
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Module.Curve.StalkParameter
import ComplexGeometry.Divisor.Structure.DivisorModule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The degree zero correction term vanishes at a Cartier fiber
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

variable (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})

local notation "s" => fiberDivisorSection hp b
local notation "g" => LineCocycle.Hom.moduleMap (contractSection s K)
local notation "R" => higherDirectImage hp K.moduleSheaf

include hd in
theorem injective_parameter_zeroImage :
    Injective (parameterAction ℂ (moduleStalk (R 0) b) (parameter b)) := by
  let : Mono g := (shortExact_divisorSequence K hd).mono_f
  obtain ⟨σ,hσ⟩ := exists_fiberLineStalkEquiv hp b K 0
  rw [← hσ]
  exact (injective_zeroImageMap_of_mono hp g b).comp σ.injective

include hd in
theorem finrank_moduleParameterKernel_zeroImage :
    finrank ℂ (moduleParameterKernel (R 0) b) = 0 := by
  unfold moduleParameterKernel
  rw [LinearMap.ker_eq_bot.mpr (injective_parameter_zeroImage hp b K hd),finrank_bot]

end ComplexGeometry
