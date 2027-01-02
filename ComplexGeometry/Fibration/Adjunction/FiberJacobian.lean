module

import ComplexGeometry.Algebra.AlternatingForm.NormalChange
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential
import ComplexGeometry.Manifold.Derivative.NormalDeterminant
public import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# The Jacobian of a parametrized smooth fiber

Extend a basis of the tangent directions of the fiber by lifts of the
base directions. This convention puts the base directions last.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {X M B : Type*}
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D)

/-- The multiplier from the ambient canonical line to that of the fiber.
Its value uses the preferred chart at the image in the base. -/
def fiberJacobian (i : X → M) (p : M → B) (x : X) : ℂ :=
  normalDeterminant e (modelDifferential F E i x) (modelDifferential E D p (i x))

/-- Use the two charts around `a` and `i a` to express this multiplier. -/
def chartFiberJacobian (i : X → M) (p : M → B) (a x : X) : ℂ :=
  normalDeterminant e (chartDifferential F E i a x) (chartDifferential E D p (i a) (i x))

variable {i : X → M} {p : M → B} {b : B}
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ i)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hc : ∀ x, p (i x) = b)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) i x))
  (hsur : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p (i x)))

include hi hp hc hinj hsur

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, F) ∞ X]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem fiberJacobian_ne_zero (x : X) : fiberJacobian e i p x ≠ 0 := by
  exact normalDeterminant_ne_zero e (hinj x) (hsur x)
    (modelDifferential_comp_of_constant hi hp hc x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, F) ∞ X]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem fiberJacobian_eq_of_lift (x : X) {w : D →ₗ[ℂ] E}
    (hw : (modelDifferential E D p (i x)).comp w = LinearMap.id) :
    fiberJacobian e i p x =
      LinearMap.det (e.toLinearMap.comp ((modelDifferential F E i x).coprod w)) := by
  exact normalDeterminant_eq_of_rightInverse e (hinj x) (hsur x)
    (modelDifferential_comp_of_constant hi hp hc x) hw

omit [FiniteDimensional ℂ E] in
theorem chartFiberJacobian_eq {a x : X}
    (ha : x ∈ (chartAt F a).source) (hm : i x ∈ (chartAt E (i a)).source) :
    chartFiberJacobian e i p a x =
      transition F x a x * fiberJacobian e i p x / transition E (i x) (i a) (i x) := by
  unfold chartFiberJacobian fiberJacobian
  rw [chartDifferential_eq ha hm, chartDifferential_along_fiber hc hm]
  rw [normalDeterminant_change_fiber e (hinj x) (hsur x)
    (modelDifferential_comp_of_constant hi hp hc x) (preferredToChart ha).symm
      (preferredToChart hm)]
  rw [det_preferredToChart hm]
  have hr : LinearMap.det (preferredToChart ha).symm.toLinearMap = transition F x a x := rfl
  rw [hr]
  have ht := transition_comp hm (mem_chart_source E (i x)) hm
  rw [transition_self hm] at ht
  have hn := transition_ne_zero (mem_chart_source E (i x)) hm
  apply (eq_div_iff hn).2
  calc
    (transition E (i a) (i x) (i x) *
        normalDeterminant e (modelDifferential F E i x) (modelDifferential E D p (i x)) *
        transition F x a x) * transition E (i x) (i a) (i x) =
      (transition E (i x) (i a) (i x) * transition E (i a) (i x) (i x)) *
        (transition F x a x * normalDeterminant e (modelDifferential F E i x)
          (modelDifferential E D p (i x))) := by ring
    _ = _ := by rw [← ht, one_mul]

theorem contMDiffAt_chartFiberJacobian (a : X) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (chartFiberJacobian e i p a) a := by
  apply contMDiffAt_normalDeterminant e
  · intro z
    exact contMDiffAt_chartDifferential hi.contMDiffAt z
  · intro z
    exact (contMDiffAt_chartDifferential hp.contMDiffAt z).comp a hi.contMDiffAt
  · have ha : ∀ᶠ x in 𝓝 a, x ∈ (chartAt F a).source :=
      (chartAt F a).open_source.mem_nhds (mem_chart_source F a)
    have hm : ∀ᶠ x in 𝓝 a, i x ∈ (chartAt E (i a)).source :=
      hi.continuous.continuousAt.eventually ((chartAt E (i a)).open_source.mem_nhds
        (mem_chart_source E (i a)))
    filter_upwards [ha, hm] with x ha hm
    exact ⟨injective_chartDifferential hinj ha hm,
      surjective_chartDifferential_along_fiber hc hsur hm,
      chartDifferential_comp_of_constant hi hp hc ha hm⟩

end ComplexGeometry
