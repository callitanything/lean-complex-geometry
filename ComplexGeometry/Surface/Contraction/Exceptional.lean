module

import ComplexGeometry.Surface.Contraction.Blowup
import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
public import ComplexGeometry.Surface.Contraction.CurveContraction
import ComplexGeometry.Surface.Contraction.Manifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The neighborhood model characterizes exceptional curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem IsEmbeddedRationalCurve.exceptional_iff_localDiffeomorph
    [FiniteDimensional ℂ E] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) ∞ Y] {f : X → Y} (hf : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)
    (hd : Module.finrank ℂ E = 2) (C : IsEmbeddedRationalCurve E i)
    (C' : IsEmbeddedRationalCurve E (f ∘ i)) :
    IsExceptionalCurveOfFirstKind E i ↔ IsExceptionalCurveOfFirstKind E (f ∘ i) := by
  have h := ((jacobianIso hf).pullback C.holomorphic).picardClass_eq
  rw [LineCocycle.pullback_comp] at h
  have hn : HasNormalDegree E i (-1) ↔ HasNormalDegree E (f ∘ i) (-1) := by
    rw [C.canonical_restriction_iff hd,C'.canonical_restriction_iff hd,← h]
  exact ⟨fun H ↦ ⟨C',hn.mp H.normal⟩,fun H ↦ ⟨C,hn.mpr H.normal⟩⟩

variable [T2Space X]

namespace Contraction

variable (D : Contraction e i)

include D in
theorem exceptional : IsExceptionalCurveOfFirstKind E i := by
  let := e.symm.toLinearEquiv.finiteDimensional
  have he : D.blowupEquiv ∘ i = PointBlowup.exceptional e D.center :=
    funext D.blowupEquiv_curve
  have h : IsExceptionalCurveOfFirstKind E (D.blowupEquiv ∘ i) := by
    rw [he]
    exact isExceptionalCurveOfFirstKind e D.center
  exact (D.curve.exceptional_iff_localDiffeomorph D.blowupEquiv.isLocalDiffeomorph
    (finrank_eq_two e) h.toIsEmbeddedRationalCurve).mpr h

theorem nonempty_iff (e : E ≃L[ℂ] ℂ × ℂ) :
    Nonempty (Contraction e i) ↔ IsExceptionalCurveOfFirstKind E i := by
  let := e.symm.toLinearEquiv.finiteDimensional
  exact ⟨fun ⟨D⟩ ↦ D.exceptional,of_exceptional e⟩

end Contraction

end ComplexGeometry
