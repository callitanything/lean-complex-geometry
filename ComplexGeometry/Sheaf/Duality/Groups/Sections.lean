module

public import ComplexGeometry.Sheaf.Duality.Groups.StrongDual
public import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology
public import ComplexGeometry.LineBundle.Section.Compact

/-!
# Cohomology in degree zero and holomorphic sections
-/

@[expose] public section

open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold
open ComplexGeometry.ANNSComparison
noncomputable section
namespace ComplexGeometry.SerreDuality

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable {ι : Type*} (L : LineCocycle E M ι)
open Module LineCocycle

def groupDualSections :
    Serre.Group (coordinateAtlas E M e) (DualSheaf E M e L) 0 ≃ₗ[ℂ]
      (L.homLine (canonicalLine E M)).sections :=
  (groupDualLine E M e L 0).trans (L.homLine (canonicalLine E M)).cohomologyZero

def groupDualStructure :
    Serre.Group (coordinateAtlas E M e) (DualSheaf E M e (trivial E M)) 0 ≃ₗ[ℂ]
      (canonicalLine E M).sections :=
  (groupDualSections E M e (trivial E M)).trans (canonicalLine E M).sectionsEquivHom.symm

def groupStructure (q : ℕ) :
    Serre.Group (coordinateAtlas E M e) (changeBase E M e (trivial E M).moduleSheaf) q ≃ₗ[ℂ]
      holomorphicCohomology E M q :=
  (groupComparison E M e _ q).trans (moduleCohomologyEquiv q (trivialModuleIso E M))

variable [CompactSpace M] [ConnectedSpace M]
omit [FiniteDimensional ℂ E] in
theorem structureZero : finrank ℂ (holomorphicCohomology E M 0) = 1 := by
  let u := moduleCohomologyEquiv 0 (trivialModuleIso E M)
  have v := (trivial E M).cohomologyZero
  have w := u.symm.trans v
  exact w.finrank_eq.trans (isTrivial_trivial E M).finrank_eq_one

end ComplexGeometry.SerreDuality
