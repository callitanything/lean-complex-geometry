module

import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineExact
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.Module.Curve.StalkParameter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Specialization dimensions for a line bundle under a proper map to a curve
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
  [T2Space X] (hpr : IsProperMap p)

local notation "s" => fiberDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

include hd hpr in
theorem finiteDimensional_fiberLineCohomology (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (divisorModule s K) q) ∧
    finrank ℂ (moduleCohomology (divisorModule s K) q) =
      finrank ℂ (moduleFiber (R q) b) + finrank ℂ (moduleParameterKernel (R (q+1)) b) := by
  have h (n : ℕ) := finiteDimensional_moduleParameterKernel b
    (K.isCoherent.higherDirectImage hp hpr n).isFiniteType
  let := (h q).2.1
  let := (h (q+1)).1
  obtain ⟨δ,he,hδ⟩ := exists_exact_fiberLineBaseChange hp b K hd q
  let := Module.Finite.of_exact he hδ
  refine ⟨inferInstance,?_⟩
  have hr := δ.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq,LinearMap.range_eq_top.mpr hδ,finrank_top,
    LinearMap.finrank_range_of_inj (injective_fiberLineBaseChange hp b K hd q),add_comm] at hr
  exact hr.symm

include hd hpr in
theorem finrank_fiberLineCohomology (q : ℕ) :
    finrank ℂ (moduleCohomology (divisorModule s K) q) =
      finrank (holomorphicGerms ℂ b) (moduleStalk (R q) b) +
        finrank ℂ (moduleParameterKernel (R q) b) +
        finrank ℂ (moduleParameterKernel (R (q+1)) b) := by
  rw [(finiteDimensional_fiberLineCohomology hp b K hd hpr q).2,
    (finiteDimensional_moduleParameterKernel b
      (K.isCoherent.higherDirectImage hp hpr q).isFiniteType).2.2]

end ComplexGeometry
