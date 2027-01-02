module

import ComplexGeometry.Sheaf.Module.Frame.RestrictedFrame
import ComplexGeometry.Divisor.Equation.LocalContraction
import ComplexGeometry.Fibration.Parameter.PullFiberParameter
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberIdealFirstMap
public import ComplexGeometry.Fibration.Parameter.FiberParameter
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk

/-!
# The local equation of the ideal inclusion over a tube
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

local notation "O" => SheafOfModules.unit (holomorphicStructureSheaf E X)
local notation "T" => pre (TopCat.ofHom (ContinuousMap.mk p hp.continuous)) D

omit [T2Space B] in
theorem exists_fiberIdealEquation :
    ∃ e : restrict T O ≅ restrict T (fiberIdealModule hp b),
      e.hom ≫ (resF T _).map (divisorIdealMap (fiberDivisorSection hp b)) =
        (localScalar (E := E) (U := T)
          (pull (holomorphicFunctionsMap hp).ringMap D (fiberParameter b i))).app (restrict T O) := by
  let P := (CurveDivisor.line (CurveDivisor.point b)).pullback hp
  have h : T ≤ P.domain b := fun _ hx ↦ i hx
  obtain ⟨s,hs,he⟩ := exists_frame_contractSection (fiberDivisorSection hp b) h
  refine ⟨frameIso hs, frameIso_equation hs _ _ ?_⟩
  let u := P.localCoeffEquiv h (P.toOpen T (fiberDivisorSection hp b))
  change (trivialModuleIso E X).hom.val.app (op T)
    ((contractSection (fiberDivisorSection hp b) (LineCocycle.trivial E X)).moduleMap.val.app
      (op T) s) = _
  rw [he, pull_fiberParameter]
  exact congrArg (fun k ↦ k.val.app (op T) u) (trivialModuleIso E X).inv_hom_id

end ComplexGeometry
