module

import ComplexGeometry.Surface.Fibration.BaseChange.FiberIdealEquation
import ComplexGeometry.Sheaf.DirectImage.Local.LocalDerivedMap
public import ComplexGeometry.Fibration.Parameter.FiberParameter
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberIdealFirstMap
public import Mathlib.RingTheory.PicardGroup

/-!
# The local equation for fiber ideals on higher direct images
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open OpenImage LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b)

/-- Higher direct images of the structure sheaf. -/
abbrev holomorphicHigherDirectImage (q : ℕ) :=
  higherDirectImage hp (SheafOfModules.unit (holomorphicStructureSheaf E X)) q

/-- The map on higher direct images induced by the inclusion of the fiber ideal. -/
abbrev fiberIdealMap (q : ℕ) :
    higherDirectImage hp (fiberIdealModule hp b) q ⟶ holomorphicHigherDirectImage hp q :=
  higherDirectImageMap hp q (divisorIdealMap (fiberDivisorSection hp b))

omit [T2Space B] in
theorem exists_fiberImageEquation (q : ℕ) :
    ∃ e : restrict D (holomorphicHigherDirectImage hp q) ≅
        restrict D (higherDirectImage hp (fiberIdealModule hp b) q),
      e.hom ≫ (resF D _).map (fiberIdealMap hp b q) =
        (localScalar (fiberParameter b i)).app (restrict D (holomorphicHigherDirectImage hp q)) := by
  obtain ⟨e,he⟩ := exists_fiberIdealEquation hp b i
  let σ := (holomorphicFunctionsMap hp).ringMap
  exact ⟨imageIso σ D q e, imageIso_equation σ D q (coeff_comm E X) (coeff_comm ℂ B)
    (divisorIdealMap (fiberDivisorSection hp b)) (fiberParameter b i) e he⟩

open holomorphicGerms
open scoped moduleStalk

omit [T2Space B] in
theorem exists_bijective_fiberIdealStalkMap (hb : b ∈ D) (q : ℕ) :
    ∃ σ : moduleStalk (holomorphicHigherDirectImage hp q) b →
        moduleStalk (higherDirectImage hp (fiberIdealModule hp b) q) b,
      Bijective σ ∧
        ∀ v, moduleStalkMap b (fiberIdealMap hp b q) (σ v) = ofOpen ℂ hb (fiberParameter b i) • v := by
  obtain ⟨e,he⟩ := exists_fiberImageEquation hp b i q
  exact exists_bijective_stalkMap_of_equation _ hb _ e he

end ComplexGeometry
