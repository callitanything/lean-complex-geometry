module

public import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology
public import ComplexGeometry.Sheaf.Comparison.ANNS.InternalHom.Twist
public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cohomology of the dualizing twist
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
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
variable {ι : Type*} (L : LineCocycle E M ι)

abbrev DualSheaf : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf :=
    (Modules.tensor (X := (coordinateAtlas E M e).object.space.toRingedSpace)
      (InternalHom.dual (changeBase E M e L.moduleSheaf))).obj
      (Tangent.omega (ComplexGeometry.ANNSComparison.pure E M e) n)

def throughIso (F : SheafOfModules.{0} (coordinateAtlas E M e).scalarSheaf)
    (i : F ≅ changeBase E M e N) (q : ℕ) :
    let _ := scalarModule F (coordinateAtlas E M e).object.scalar q
    (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj F ≃ₗ[ℂ] moduleCohomology N q := by
  let _ := scalarModule F (coordinateAtlas E M e).object.scalar q
  let _ := scalarModule (changeBase E M e N) (coordinateAtlas E M e).object.scalar q
  let f := ((Underlying.D (coordinateAtlas E M e).scalarSheaf q).mapIso i).toLinearEquiv
  let u : (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj F ≃ₗ[ℂ]
      (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj (changeBase E M e N) :=
    { toFun := fun x ↦ f x
      map_add' := fun x y ↦ map_add f x y
      map_smul' := fun c x ↦ f.map_smul ((coordinateAtlas E M e).object.scalar c) x
      invFun := fun y ↦ f.symm y
      left_inv := fun x ↦ f.symm_apply_apply x
      right_inv := fun y ↦ f.apply_symm_apply y }
  exact u.trans (derivedEquiv E M e N q)

/-- Transport the cohomology of the dual coefficients to the line of canonical-valued maps. -/
def dualComparison (q : ℕ) :
    let _ := scalarModule (DualSheaf E M e L) (coordinateAtlas E M e).object.scalar q
    (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj (DualSheaf E M e L) ≃ₗ[ℂ]
      (L.homLine (canonicalLine E M)).cohomology q :=
  throughIso E M e _ _ (SheafMatch.twistIso E M e L) q

/-- The degree-zero comparison has values in global sections. -/
def dualZero :
    let _ := scalarModule (DualSheaf E M e L) (coordinateAtlas E M e).object.scalar 0
    (Underlying.D (coordinateAtlas E M e).scalarSheaf 0).obj (DualSheaf E M e L) ≃ₗ[ℂ]
      (L.homLine (canonicalLine E M)).sections := by
  let _ := scalarModule (DualSheaf E M e L) (coordinateAtlas E M e).object.scalar 0
  exact (dualComparison E M e L 0).trans (L.homLine (canonicalLine E M)).cohomologyZero

/-- For a canonical source, the dual coefficients give structure sheaf cohomology. -/
def dualCanonical (q : ℕ) :
    let _ := scalarModule (DualSheaf E M e (canonicalLine E M)) (coordinateAtlas E M e).object.scalar q
    (Underlying.D (coordinateAtlas E M e).scalarSheaf q).obj (DualSheaf E M e (canonicalLine E M)) ≃ₗ[ℂ]
      holomorphicCohomology E M q := by
  let _ := scalarModule (DualSheaf E M e (canonicalLine E M)) (coordinateAtlas E M e).object.scalar q
  let a := (LineCocycle.dualTensor (canonicalLine E M)).moduleIso ≪≫ LineCocycle.trivialModuleIso E M
  exact (dualComparison E M e (canonicalLine E M) q).trans (moduleCohomologyEquiv q a)

end ComplexGeometry.ANNSComparison
