module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreIdealEquation
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalDerivedMap

/-!
# The local equation for fibre ideals on higher direct images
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

/-- The map on higher direct images induced by the inclusion of the fibre ideal. -/
abbrev fibreIdealMap (q : ℕ) :
    higherDirectImage hp (fibreIdealModule hp b) q ⟶ holomorphicHigherDirectImage hp q :=
  higherDirectImageMap hp q (divisorIdealMap (fibreDivisorSection hp b))

theorem exists_fibreImageEquation (q : ℕ) :
    ∃ e : restrict D (holomorphicHigherDirectImage hp q) ≅
        restrict D (higherDirectImage hp (fibreIdealModule hp b) q),
      e.hom ≫ (resF D _).map (fibreIdealMap hp b q) =
        (localScalar (fibreParameter b i)).app (restrict D (holomorphicHigherDirectImage hp q)) := by
  obtain ⟨e,he⟩ := exists_fibreIdealEquation hp b i
  let σ := (holomorphicFunctionsMap hp).ringMap
  exact ⟨imageIso σ D q e, imageIso_equation σ D q (coeff_comm E X) (coeff_comm ℂ B)
    (divisorIdealMap (fibreDivisorSection hp b)) (fibreParameter b i) e he⟩

open holomorphicGerms
open scoped moduleStalk

theorem exists_bijective_fibreIdealStalkMap (hb : b ∈ D) (q : ℕ) :
    ∃ σ : moduleStalk (holomorphicHigherDirectImage hp q) b →
        moduleStalk (higherDirectImage hp (fibreIdealModule hp b) q) b,
      Bijective σ ∧
        ∀ v, moduleStalkMap b (fibreIdealMap hp b q) (σ v) = ofOpen ℂ hb (fibreParameter b i) • v := by
  obtain ⟨e,he⟩ := exists_fibreImageEquation hp b i q
  exact exists_bijective_stalkMap_of_equation _ hb _ e he

end ComplexGeometry
