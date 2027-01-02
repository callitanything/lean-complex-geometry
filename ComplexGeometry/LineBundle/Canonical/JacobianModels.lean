module

import ComplexGeometry.Manifold.Derivative.ModelDeterminant
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Iso
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# The determinant morphism between canonical lines with different models
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  (e : F ≃ₗ[ℂ] E) {p : X → Y}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)

/-- The linear identification is used to compare the volume coordinates
on the two model spaces. The morphism is defined also at ramification points. -/
def jacobianHomOfEquiv :
    ((canonicalLine F Y).pullback hp).Hom (canonicalLine E X) :=
  ⟨fun x ↦ LinearMap.det (e.toLinearMap.comp (modelDifferential E F p x)), by
    apply (LineCocycle.mem_hom_iff_at_index _ _).mpr
    intro a
    apply (contMDiffAt_det_chartDifferential e (hp a)).congr_of_eventuallyEq
    filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds
      ((chartAt F (p a)).open_source.mem_nhds (mem_chart_source F (p a)))] with x hx
    exact (det_chartDifferential_of_equiv e (p := p) a (x := x) hx).symm⟩

theorem jacobianHomOfEquiv_coeff (a : X) {x : X} (h : p x ∈ (chartAt F (p a)).source) :
    (((canonicalLine F Y).pullback hp).homLine (canonicalLine E X)).coeff
        (jacobianHomOfEquiv e hp).val (p a,a) x =
      LinearMap.det (e.toLinearMap.comp (chartDifferential E F p a x)) := by
  rw [LineCocycle.homLine_coeff]
  exact (det_chartDifferential_of_equiv e a h).symm

theorem jacobianHomOfEquiv_ne_zero_iff (x : X) :
    (jacobianHomOfEquiv e hp).val x ≠ 0 ↔ Injective (modelDifferential E F p x) := by
  change LinearMap.det (e.toLinearMap.comp (modelDifferential E F p x)) ≠ 0 ↔ _
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]
  exact ⟨fun h _ _ he ↦ h (congrArg e he),fun h ↦ e.injective.comp h⟩

/-- Changing the model identification multiplies the determinant
morphism by one constant scalar. -/
theorem jacobianHomOfEquiv_change (e' : F ≃ₗ[ℂ] E) :
    jacobianHomOfEquiv e' hp =
      LinearMap.det (e'.toLinearMap.comp e.symm.toLinearMap) • jacobianHomOfEquiv e hp := by
  apply Subtype.ext
  funext x
  change LinearMap.det (e'.toLinearMap.comp (modelDifferential E F p x)) =
    _ * LinearMap.det (e.toLinearMap.comp (modelDifferential E F p x))
  rw [← LinearMap.det_comp]
  congr 1
  ext v
  simp

/-- Local biholomorphisms between complex manifolds with different
model spaces identify the pullback of the canonical line with the source line. -/
def jacobianIsoOfEquiv (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) :
    ((canonicalLine F Y).pullback hp.contMDiff).Iso (canonicalLine E X) where
  hom := jacobianHomOfEquiv e hp.contMDiff
  ne_zero x := (jacobianHomOfEquiv_ne_zero_iff e hp.contMDiff x).mpr
    ((hp x).mfderivToContinuousLinearEquiv (by simp)).injective

end ComplexGeometry
