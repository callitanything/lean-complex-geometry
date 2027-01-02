module

import ComplexGeometry.Surface.Contraction.Iso
import ComplexGeometry.Fibration.Parameter.PullFiberParameter
import ComplexGeometry.Sheaf.DirectImage.Local.LocalDerivedMap
public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
public import ComplexGeometry.Curve.Point.Kernel
public import ComplexGeometry.Fibration.Parameter.FiberParameter
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Multiplication by a parameter on direct images with line bundle coefficients
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open OpenImage LineCocycle

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)
  {D : Opens B} (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b)

local notation "P" => LineCocycle.pullback (CurveDivisor.line (CurveDivisor.point b)) hp
local notation "g" => LineCocycle.Hom.moduleMap (contractSection (fiberDivisorSection hp b) K)
local notation "T" => pre (TopCat.ofHom (ContinuousMap.mk p hp.continuous)) D

omit [T2Space B] in
theorem exists_fiberLineEquation :
    ∃ e : restrict T K.moduleSheaf ≅ restrict T (LineCocycle.homLine P K).moduleSheaf,
      e.hom ≫ (resF T _).map g =
        (localScalar (E := E) (U := T)
          (pull (holomorphicFunctionsMap hp).ringMap D (fiberParameter b i))).app
          (restrict T K.moduleSheaf) := by
  have h : T ≤ LineCocycle.domain P b := fun _ hx ↦ i hx
  refine ⟨homFrameIsoOver K h, ?_⟩
  rw [pull_fiberParameter]
  exact homFrameIsoOver_equation K h (fiberDivisorSection hp b)

omit [T2Space B] in
/-- The local equation on the base, in every degree. -/
theorem exists_fiberLineImageEquation (q : ℕ) :
    ∃ e : restrict D (higherDirectImage hp K.moduleSheaf q) ≅
        restrict D (higherDirectImage hp (LineCocycle.homLine P K).moduleSheaf q),
      e.hom ≫ (resF D _).map (higherDirectImageMap hp q g) =
        (localScalar (fiberParameter b i)).app
          (restrict D (higherDirectImage hp K.moduleSheaf q)) := by
  obtain ⟨e,he⟩ := exists_fiberLineEquation hp b K i
  let σ := (holomorphicFunctionsMap hp).ringMap
  exact ⟨imageIso σ D q e, imageIso_equation σ D q (coeff_comm E X) (coeff_comm ℂ B)
    g (fiberParameter b i) e he⟩

open holomorphicGerms
open scoped moduleStalk

omit [T2Space B] in
theorem exists_bijective_fiberLineStalkMap (hb : b ∈ D) (q : ℕ) :
    ∃ σ : moduleStalk (higherDirectImage hp K.moduleSheaf q) b →
        moduleStalk (higherDirectImage hp (LineCocycle.homLine P K).moduleSheaf q) b,
      Bijective σ ∧
        ∀ v, moduleStalkMap b (higherDirectImageMap hp q g) (σ v) =
          ofOpen ℂ hb (fiberParameter b i) • v := by
  obtain ⟨e,he⟩ := exists_fiberLineImageEquation hp b K i q
  exact exists_bijective_stalkMap_of_equation _ hb _ e he

end ComplexGeometry
