module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveSuccMap
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCech
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Factoring a power of a section at the sheaf level
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- Multiplication by a successor power factors at the sheaf level. -/
theorem integralPowerSheafMap_succ_factor (m : ℕ) :
    ∃ e : (F.homLine (F.power (m + 1 : ℕ))).Iso (F.power m),
      F.integralPowerSheafMap s (m + 1) =
        F.integralPowerSheafMap s m ≫ additiveSheafMap e.symm.hom.moduleMap ≫
          additiveSheafMap (contractSection s (F.power (m + 1 : ℕ))).moduleMap := by
  obtain ⟨e,he⟩ := exists_powerSection_succ_factor (F := F) (s := s) m
  refine ⟨e,?_⟩
  have hm : ((F.power m).sectionsEquivHom (F.powSection s m)).moduleMap ≫
      e.symm.hom.moduleMap ≫ (contractSection s (F.power (m + 1 : ℕ))).moduleMap =
        ((F.power (m + 1 : ℕ)).sectionsEquivHom (F.powSection s (m + 1))).moduleMap := by
    rw [← Category.assoc, ← Hom.moduleMap_comp, ← Hom.moduleMap_comp, he]
  dsimp only [integralPowerSheafMap]
  simp only [Category.assoc, ← Functor.map_comp, hm]

end ComplexGeometry.LineCocycle
