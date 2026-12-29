module

public import ComplexGeometry.Surface.Blowup.Pencil.RatioCharts
public import ComplexGeometry.Manifold.Derivative.LocalInverse
public import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Criticality in a fixed chart on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {y : PointBlowup e a}

theorem noncritical_exceptional (hy : blowdown e a y = a) :
    modelDifferential E ℂ D.projection y ≠ 0 := by
  obtain ⟨z,rfl⟩ : y ∈ range (exceptional e a) := by
    rw [range_exceptional]
    exact hy
  have hi := D.exceptional_degree_one.2 z
  rw [mfderiv_comp z ((D.holomorphic _).mdifferentiableAt (by simp))
    ((contMDiff_exceptional e a z).mdifferentiableAt (by simp))] at hi
  intro hz
  apply one_ne_zero (α := ℂ)
  apply hi
  refine (DFunLike.congr_fun hz _).trans ?_
  exact (map_zero ((mfderiv 𝓘(ℂ,E) 𝓘(ℂ) D.projection (exceptional e a z)).comp
    (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (exceptional e a) z))).symm

theorem critical_iff_chart {b : RiemannSphere} {f : M → ℂ}
    (hy : blowdown e a y ≠ a)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (blowdown e a y))
    (hb : D.projection y ∈ (chartAt ℂ b).source)
    (he : (chartAt ℂ b) ∘ D.projection =ᶠ[𝓝 y] f ∘ blowdown e a) :
    modelDifferential E ℂ D.projection y = 0 ↔ modelDifferential E ℂ f (blowdown e a y) = 0 := by
  have hc := isLocalDiffeomorphAt_chartAt hb
  have hd := isLocalDiffeomorphAt_blowdown e a (p := y) hy
  have hh := he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))
  rw [mfderiv_comp y (hc.contMDiffAt.mdifferentiableAt (by simp))
    ((D.holomorphic _).mdifferentiableAt (by simp)),
    mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (hd.contMDiffAt.mdifferentiableAt (by simp))] at hh
  constructor
  · intro h
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := (hd.mfderivToContinuousLinearEquiv (by simp)).surjective w
    refine (DFunLike.congr_fun hh v).symm.trans ?_
    have h₀ : mfderiv 𝓘(ℂ,E) 𝓘(ℂ) D.projection y v = 0 := DFunLike.congr_fun h v
    exact (congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ b) (D.projection y)) h₀).trans
      (map_zero _)
  · intro h
    apply LinearMap.ext
    intro v
    apply (hc.mfderivToContinuousLinearEquiv (by simp)).injective
    refine Eq.trans ?_ ((map_zero (hc.mfderivToContinuousLinearEquiv (by simp))).symm)
    refine (DFunLike.congr_fun hh v).trans ?_
    exact DFunLike.congr_fun h _

end ComplexGeometry.PointBlowup.PencilResolution
