module

import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineEquation
public import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberImageCohomology
import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.Parameter.FiberParameter
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Restriction of a higher image stalk to a full Cartier fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

local notation "s" => fiberDivisorSection hp b

omit [T2Space B] in
theorem subsingleton_fiberLine_off (x : X) (hx : p x ≠ b) :
    Subsingleton (moduleStalk (divisorModule s K) x) :=
  (isDivisorLine_divisorModule K s).subsingleton (mt (fiberDivisorSection_zero_iff hp b x).mp hx)

/-- Restriction to the fiber with all its multiplicities, induced by the quotient map. -/
def fiberLineRestriction (q : ℕ) :
    moduleStalk (higherDirectImage hp K.moduleSheaf q) b →ₗ[ℂ]
      moduleCohomology (divisorModule s K) q :=
  (imageGermEquivOfFiber hp (subsingleton_fiberLine_off hp b K) q).symm.toLinearMap.comp
    (moduleStalkMap b (higherDirectImageMap hp q (divisorProjection s K)))

variable (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})

include hd in
theorem exact_fiberLineRestriction (q : ℕ) :
    Function.Exact (moduleStalkMap b (higherDirectImageMap hp q (contractSection s K).moduleMap))
      (fiberLineRestriction hp b K q) := by
  apply LinearEquiv.postcomp_exact_iff_exact.mpr
  exact higherDirectImageMap_exact hp (shortExact_divisorSequence K hd) q b

open holomorphicGerms
open scoped moduleStalk

include hd in
/-- The kernel consists precisely of the multiples of the germ of a local parameter. -/
theorem fiberLineRestriction_eq_zero_iff {D : Opens B}
    (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b) (hb : b ∈ D)
    (q : ℕ) (v : moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :
    fiberLineRestriction hp b K q v = 0 ↔
      ∃ w : moduleStalk (higherDirectImage hp K.moduleSheaf q) b,
        ofOpen ℂ hb (fiberParameter b i) • w = v := by
  obtain ⟨σ,hσ,he⟩ := exists_bijective_fiberLineStalkMap hp b K i hb q
  rw [exact_fiberLineRestriction hp b K hd q v]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := hσ.2 z
    exact ⟨w,(he w).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨σ w,he w⟩

end ComplexGeometry
