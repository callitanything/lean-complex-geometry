module

public import ComplexGeometry.Surface.Fibration.VerticalField.VectorFrame
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Algebra.AlternatingForm.PlaneWedgeRank
import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceChartVector
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential

/-!
# Continuity and invertibility of the frame obtained from coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [FiniteDimensional ℂ E] {x : M} {z w : M → ℂ}

theorem chartWedge_ne_of_local_pair (k : Basis (Fin 2) ℂ E)
    (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y ↦ (z y,w y)) x) :
    chartWedge k z w x x ≠ 0 := by
  let u (y : M) := (z y,w y)
  have hi : Injective (modelDifferential E (ℂ × ℂ) u x) :=
    (hq.mfderivToContinuousLinearEquiv (by simp)).injective
  rw [chartWedge_self]
  apply (planeWedge_ne_zero_iff k).mpr
  intro v t h
  have h₁ : modelDifferential E ℂ z x v = modelDifferential E ℂ z x t := congrArg Prod.fst h
  have h₂ : modelDifferential E ℂ w x v = modelDifferential E ℂ w x t := congrArg Prod.snd h
  have he (l : ℂ × ℂ →L[ℂ] ℂ) (h : modelDifferential E ℂ (l ∘ u) x v =
      modelDifferential E ℂ (l ∘ u) x t) :
      l (modelDifferential E (ℂ × ℂ) u x v) = l (modelDifferential E (ℂ × ℂ) u x t) := by
    rw [modelDifferential_linear_comp l hq.contMDiffAt,
      modelDifferential_linear_comp l hq.contMDiffAt] at h
    exact h
  exact hi (Prod.ext (he (ContinuousLinearMap.fst ℂ ℂ ℂ) h₁) (he (ContinuousLinearMap.snd ℂ ℂ ℂ) h₂))

omit [FiniteDimensional ℂ E] in
theorem continuousAt_surfaceVectorFrame (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x) (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x)
    {A B C D : M → ℂ} (hA : ContinuousAt A x) (hB : ContinuousAt B x)
    (hC : ContinuousAt C x) (hD : ContinuousAt D x) :
    ContinuousAt (fun y ↦ surfaceVectorFrame e (chartDifferential E ℂ z x y)
      (chartDifferential E ℂ w x y) (A y) (B y) (C y) (D y)) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  exact hD.smul ((((hB.mul continuousAt_const).add (hA.mul continuousAt_const)).smul
    (contMDiffAt_chartVector e hz).continuousAt).sub ((hC.mul continuousAt_const).smul
      (contMDiffAt_chartVector e hw).continuousAt))

end ComplexGeometry
