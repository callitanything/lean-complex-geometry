module

import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineEuler
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberUpperBound
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Sheaf.Module.Curve.StalkIndex
import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineRestriction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Invariance of the Euler characteristic on full Cartier fibers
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

include hpr in
theorem eventually_subsingleton_fiberLineCohomology :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology (divisorModule s K) q) :=
  eventually_subsingleton_cohomology_of_fiber hp hpr (isCoherent_divisorModule s K)
    (subsingleton_fiberLine_off hp b K)

include hd hpr in
theorem eventually_fiberLineEuler_eq_sum :
    ∀ᶠ n in atTop, moduleEulerChar (divisorModule s K) =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * finrank (holomorphicGerms ℂ b) (moduleStalk (R q) b) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (eventually_subsingleton_fiberLineCohomology hp b K hpr)
  exact (eventually_ge_atTop m).mono fun _ hn ↦
    fiberLineEuler_eq_sum hp b K hd hpr (fun q hq ↦ hm q (hn.trans hq))

include hd hpr in
/-- Only the two fibers under comparison have to be Cartier. The section
and the quotient retain their vanishing multiplicities. -/
theorem moduleEulerChar_fiberLine_eq [PreconnectedSpace B] (c : B)
    (hc : Dense {x | (fiberDivisorSection hp c).val x ≠ 0}) :
    moduleEulerChar (divisorModule s K) =
      moduleEulerChar (divisorModule (fiberDivisorSection hp c) K) := by
  obtain ⟨n,hb,hc'⟩ := ((eventually_fiberLineEuler_eq_sum hp b K hd hpr).and
    (eventually_fiberLineEuler_eq_sum hp c K hc hpr)).exists
  rw [hb,hc']
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [finrank_moduleStalk_eq_of_preconnected (K.isCoherent.higherDirectImage hp hpr q) b c]

end ComplexGeometry
