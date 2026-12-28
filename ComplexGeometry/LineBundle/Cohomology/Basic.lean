module

public import ComplexGeometry.LineBundle.Sheaf.HomSheaf
public import ComplexGeometry.LineBundle.Sheaf.LocallyFree
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero

/-!
# Cohomology of a line bundle

Evaluation in degree zero respects the action on sections in the
preferred frames. The canonical power comparison works in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

namespace LineCocycle

variable {ι κ : Type*} (L : LineCocycle E M ι)

/-- Sheaf cohomology of the line presented by the cocycle. -/
abbrev cohomology (q : ℕ) := moduleCohomology L.moduleSheaf q

/-- Global sections compute the zeroth cohomology group. -/
def cohomologyZero : L.cohomology 0 ≃ₗ[ℂ] L.sections :=
  LinearEquiv.trans
    (show L.cohomology 0 ≃ₗ[ℂ] L.sectionsOn ⊤ from
      { toAddEquiv := moduleCohomologyZero L.moduleSheaf
        map_smul' := by
          intro c x
          have h := moduleCohomologyZero_smul L.moduleSheaf c x
          apply Subtype.ext
          funext y
          exact congrFun (congrArg Subtype.val h) y
      })
    L.sectionsTopEquiv.symm

variable {L} {K : LineCocycle E M κ}

theorem cohomologyZero_naturality (a : L.Hom K) (x : L.cohomology 0) :
    K.cohomologyZero (moduleCohomologyMap 0 a.moduleMap x) =
      a.mapSections (L.cohomologyZero x) := by
  apply K.sectionsTopEquiv.injective
  simp only [cohomologyZero, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  funext y
  have hn := congrFun (congrArg Subtype.val (moduleCohomologyZero_naturality a.moduleMap x)) y
  have hv := L.sectionsTopEquiv_apply (L.sectionsTopEquiv.symm (moduleCohomologyZero L.moduleSheaf x)) y
  erw [LinearEquiv.apply_symm_apply] at hv
  change (moduleCohomologyZero K.moduleSheaf (moduleCohomologyMap 0 a.moduleMap x)).val y = _
  rw [hn]
  change a.val y.val * (moduleCohomologyZero L.moduleSheaf x).val y =
    a.val y.val * (L.sectionsTopEquiv.symm (moduleCohomologyZero L.moduleSheaf x)).val y.val
  rw [← hv]

end LineCocycle

variable (E M) [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The comparison with the canonical powers, in all degrees. -/
def canonicalLineCohomologyEquiv (m : ℤ) (q : ℕ) :
    ((canonicalLine E M).power m).cohomology q ≃ₗ[ℂ]
      moduleCohomology (canonicalPowerModule E M m) q :=
  moduleCohomologyEquiv q (canonicalLineModuleIso E M m)

/-- The original signed section space is also the cohomology in degree zero. -/
def canonicalPowerCohomologyZero (m : ℤ) :
    moduleCohomology (canonicalPowerModule E M m) 0 ≃ₗ[ℂ] canonicalPower E M m :=
  (canonicalLineCohomologyEquiv E M m 0).symm.trans
    ((canonicalLine E M).power m).cohomologyZero

end ComplexGeometry
