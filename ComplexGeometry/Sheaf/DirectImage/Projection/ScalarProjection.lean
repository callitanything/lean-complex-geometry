module

import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
public import ComplexGeometry.Sheaf.DirectImage.Projection.ModuleProjection
public import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
public import ComplexGeometry.Sheaf.Module.Scalar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Constant scalars on the short exact rows of a module resolution
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

def scalarRowEnd (T : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X)))
    (c : ℂ) : T ⟶ T where
  τ₁ := scalarEnd _ c
  τ₂ := scalarEnd _ c
  τ₃ := scalarEnd _ c
  comm₁₂ := scalarEnd_naturality _ _
  comm₂₃ := scalarEnd_naturality _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {B : Type} [TopologicalSpace B] [ChartedSpace F B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (J : InjectiveResolution A)

theorem scalarEnd_moduleProjection (c : ℂ) :
    (holomorphicPushforward hp).map (scalarEnd (syz J 1) c) ≫
        moduleProjection (holomorphicFunctionsMap hp).ringMap J =
      moduleProjection (holomorphicFunctionsMap hp).ringMap J ≫
        scalarEnd (((direct (holomorphicFunctionsMap hp).ringMap).rightDerived 1).obj A) c := by
  rw [scalarEnd_pushforward hp (syz J 1) c]
  exact scalarEnd_naturality (moduleProjection (holomorphicFunctionsMap hp).ringMap J) c

end ComplexGeometry
