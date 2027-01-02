module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineKernel
public import ComplexGeometry.Sheaf.DirectImage.Vanishing.VanishingOpen
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineRestriction
import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Consequences of vanishing on a single full fiber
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

variable (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0}) [T2Space X] (hpr : IsProperMap p)

include hd hpr

theorem eventually_subsingleton_imageStalk_of_subsingleton_fiberLine (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) q)) :
    ∀ᶠ y in 𝓝 b, Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf q) y) :=
  eventually_subsingleton_moduleStalk (K.isCoherent.higherDirectImage hp hpr q).isFiniteType
    (subsingleton_imageStalk_of_subsingleton_fiberLine hp b K hd hpr q hz)

/-- The obstruction in the next degree vanishes locally if that degree
vanishes on the full fiber. -/
theorem surjective_fiberLineRestriction_of_subsingleton_succ (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) (q+1))) :
    Surjective (fiberLineRestriction hp b K q) := by
  have hv := subsingleton_imageStalk_of_subsingleton_fiberLine hp b K hd hpr (q+1) hz
  obtain ⟨σ,hσ,_⟩ := exists_bijective_fiberLineStalkMap hp b K le_rfl
    (CurveDivisor.mem_domain (CurveDivisor.point b) b) (q+1)
  have ht := hσ.2.subsingleton
  have he := higherDirectImageMap_exact_δ hp (shortExact_divisorSequence K hd) q b
  apply (imageGermEquivOfFiber hp (subsingleton_fiberLine_off hp b K) q).symm.surjective.comp
  exact fun v ↦ (he v).mp (ht.elim _ _)

/-- An actual isomorphism from the special fiber of the direct image.
Only vanishing in the next degree at the specified point is used. -/
def fiberLineBaseChangeOfVanishing (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
    (hpr : IsProperMap p) (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) (q+1))) :
    moduleFiber (higherDirectImage hp K.moduleSheaf q) b ≃ₗ[ℂ]
      moduleCohomology (divisorModule s K) q :=
  (Submodule.quotEquivOfEq _ _ (ker_fiberLineRestriction hp b K hd q).symm).trans
    ((fiberLineRestriction hp b K q).quotKerEquivOfSurjective
      (surjective_fiberLineRestriction_of_subsingleton_succ hp b K hd hpr q hz))

theorem fiberLineBaseChangeOfVanishing_apply (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) (q+1)))
    (v : moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :
    fiberLineBaseChangeOfVanishing hp b K hd hpr q hz (moduleFiberMap _ b v) =
      fiberLineRestriction hp b K q v := rfl

end ComplexGeometry
