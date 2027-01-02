module

import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.ScalarBound
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.LocalRank
public import ANNS.ChapterII.InternalHomFunctor
public import ANNS.ChapterIII.CartanSerreScalars
public import ANNS.ChapterIII.HolomorphicOmega
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.CanonicalLine

/-!
# Dimension bound for a dual bundle with trivial canonical line
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry.CartanSerre
open CategoryTheory.Limits
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev dualObject : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf :=
    (Modules.tensor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (InternalHom.dual (changeBase E M e N))).obj (Tangent.omega (ComplexGeometry.ANNSComparison.pure E M e) n)

/-- Bound the space of dual sections when the canonical line is trivial and all functionals are proportional. -/
theorem finrank_dual_bound
    {r : ℕ} (hf : HasFrames E M N r) (hk : (canonicalLine E M).IsTrivial)
    (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M))
    (h : ∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M),
      ∃ c : ℂ, f = π ≫ scalarEnd _ c) :
    let _ := scalarModule (dualObject E M e N) (coordinateAtlas E M e).object.scalar 0
    Module.finrank ℂ ((Underlying.D (coordinateAtlas E M e).scalarSheaf 0).obj
      (dualObject E M e N)) ≤ 1 := by
  obtain ⟨i⟩ := (canonicalLine E M).isTrivial_iff_iso.mp hk
  let j := i.moduleIso.symm ≪≫ LineCocycle.trivialModuleIso E M
  let z := (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso j
  exact SheafMatch.finrank_hom_bound E M e N _ _
    ((InternalHom.proposition_3_108_tensor (rankTransport E M e N hf).finite).app _ ≪≫
    (InternalHom.functor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (changeBase E M e N)).mapIso (canonicalIso E M e ≪≫ z)) π h

end ComplexGeometry.ANNSComparison
