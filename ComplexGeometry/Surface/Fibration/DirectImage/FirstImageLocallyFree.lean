module

import ComplexGeometry.Sheaf.Support.ParameterPointSupport
import ComplexGeometry.Sheaf.Module.Curve.CurveLocallyFree
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageSpecialization
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Sheaf.Support.PointSupport
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Sheaf.Module.Curve.CurveFreeTuple

/-!
# Local freeness of the first direct image for surface fibrations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

open HolomorphicModule

include hpr hc d

theorem hasNoPointSections_holomorphicFirstDirectImage :
    HasNoPointSections (holomorphicFirstDirectImage hp) :=
  hasNoPointSections_of_injective_parameter
    ((isCoherent_structureSheaf E X).higherDirectImage hp hpr 1)
    (fun b ↦ injective_parameter_holomorphicFirstDirectImage hp b hpr hc d)

/-- The first higher direct image is locally free also at multiple
and singular fibers. No compactness assumption on the base is needed. -/
theorem isLocallyFree_holomorphicFirstDirectImage :
    (holomorphicFirstDirectImage hp).IsLocallyFree :=
  isLocallyFree_of_hasNoPointSections
    ((isCoherent_structureSheaf E X).higherDirectImage hp hpr 1)
    (hasNoPointSections_holomorphicFirstDirectImage hp hpr hc d)

theorem exists_freeTuple_holomorphicFirstDirectImage (b : B) :
    ∃ V : Opens B, b ∈ V ∧ ∃ (I : Type) (_ : Fintype I)
      (s : I → onOpen (holomorphicFirstDirectImage hp) V), IsFreeTuple s :=
  exists_freeTuple_of_hasNoPointSections
    ((isCoherent_structureSheaf E X).higherDirectImage hp hpr 1)
    (hasNoPointSections_holomorphicFirstDirectImage hp hpr hc d) b

end ComplexGeometry
