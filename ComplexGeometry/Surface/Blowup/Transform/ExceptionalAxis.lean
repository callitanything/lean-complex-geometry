module

public import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
public import ComplexGeometry.AnalyticSet.Equation.RegularEquation
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
public import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve

/-!
# A local equation of the exceptional divisor pulled back from the surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem isLocalDiffeomorphAt_coord (c : Bool) {p : PointBlowup e a}
    (hp : p ∈ (coord e a c).source) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (coord e a c) p :=
  (localCoordinates e a c).isLocalDiffeomorphAt _ _ _ hp

omit [FiniteDimensional ℂ E] in
theorem isRegularEquationAt_axis (c : Bool) {p : PointBlowup e a}
    (hp : p ∈ (coord e a c).source) :
    IsRegularEquationAt E (range (exceptional e a))
      ((axis c ∘ centeredChart e a) ∘ blowdown e a) p := by
  let ℓ := ContinuousLinearMap.fst ℂ ℂ ℂ
  let C := coord e a c
  have hC := isLocalDiffeomorphAt_coord e a c hp
  have hℓ : ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ ℓ := ℓ.contDiff.contMDiff
  change IsRegularEquationAt E _ (ℓ ∘ C) p
  refine ⟨(hℓ _).comp p hC.contMDiffAt,?_,fun _ ↦ ?_⟩
  · filter_upwards [C.open_source.mem_nhds hp] with q hq
    have he := coord_symm_eq_center e a c (C.map_source hq)
    rw [(coord e a c).left_inv hq] at he
    rw [range_exceptional]
    exact he.symm
  · rw [mfderiv_comp p ((hℓ _).mdifferentiableAt (by simp))
      (hC.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,ℓ.fderiv]
    have hsur : Surjective ℓ := fun z ↦ ⟨(z,0),rfl⟩
    exact hsur.comp (hC.mfderivToContinuousLinearEquiv (by simp)).surjective

end PointBlowup

end ComplexGeometry
