module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineKernel
public import ComplexGeometry.Sheaf.DirectImage.Vanishing.VanishingOpen

/-!
# Consequences of vanishing on a single full fibre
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

local notation "s" => fibreDivisorSection hp b

variable (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0}) [T2Space X] (hpr : IsProperMap p)

include hd hpr

theorem eventually_subsingleton_imageStalk_of_subsingleton_fibreLine (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) q)) :
    ∀ᶠ y in 𝓝 b, Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf q) y) :=
  eventually_subsingleton_moduleStalk (K.isCoherent.higherDirectImage hp hpr q).isFiniteType
    (subsingleton_imageStalk_of_subsingleton_fibreLine hp b K hd hpr q hz)

/-- The obstruction in the next degree vanishes locally if that degree
vanishes on the full fibre. -/
theorem surjective_fibreLineRestriction_of_subsingleton_succ (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) (q+1))) :
    Surjective (fibreLineRestriction hp b K q) := by
  have hv := subsingleton_imageStalk_of_subsingleton_fibreLine hp b K hd hpr (q+1) hz
  obtain ⟨σ,hσ,_⟩ := exists_bijective_fibreLineStalkMap hp b K le_rfl
    (CurveDivisor.mem_domain (CurveDivisor.point b) b) (q+1)
  have ht := hσ.2.subsingleton
  have he := higherDirectImageMap_exact_δ hp (shortExact_divisorSequence K hd) q b
  apply (imageGermEquivOfFibre hp (subsingleton_fibreLine_off hp b K) q).symm.surjective.comp
  exact fun v ↦ (he v).mp (ht.elim _ _)

/-- An actual isomorphism from the special fibre of the direct image.
Only vanishing in the next degree at the specified point is used. -/
def fibreLineBaseChangeOfVanishing (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
    (hpr : IsProperMap p) (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) (q+1))) :
    moduleFibre (higherDirectImage hp K.moduleSheaf q) b ≃ₗ[ℂ]
      moduleCohomology (divisorModule s K) q :=
  (Submodule.quotEquivOfEq _ _ (ker_fibreLineRestriction hp b K hd q).symm).trans
    ((fibreLineRestriction hp b K q).quotKerEquivOfSurjective
      (surjective_fibreLineRestriction_of_subsingleton_succ hp b K hd hpr q hz))

theorem fibreLineBaseChangeOfVanishing_apply (q : ℕ)
    (hz : Subsingleton (moduleCohomology (divisorModule s K) (q+1)))
    (v : moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :
    fibreLineBaseChangeOfVanishing hp b K hd hpr q hz (moduleFibreMap _ b v) =
      fibreLineRestriction hp b K q v := rfl

end ComplexGeometry
