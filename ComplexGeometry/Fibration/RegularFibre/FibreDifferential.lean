module

public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Tangent maps along a fibre

In preferred coordinates the tangent maps compose to zero. In a
neighbourhood of a point one can use a fixed pair of charts. The target
chart of the projection does not move along a fibre.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {X M B : Type*}
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable {i : X → M} {p : M → B} {b : B}
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ i)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hc : ∀ x, p (i x) = b)

omit [IsManifold 𝓘(ℂ, F) ∞ X] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B] in
include hi hp hc in
theorem modelDifferential_comp_of_constant (x : X) :
    (modelDifferential E D p (i x)).comp (modelDifferential F E i x) = 0 := by
  have hfun : p ∘ i = fun _ ↦ b := funext hc
  have h := mfderiv_comp x (hp.contMDiffAt.mdifferentiableAt (by simp))
    (hi.contMDiffAt.mdifferentiableAt (by simp))
  rw [hfun, mfderiv_const] at h
  exact congrArg ContinuousLinearMap.toLinearMap h.symm

theorem chartDifferential_eq {a x : X}
    (ha : x ∈ (chartAt F a).source) (hm : i x ∈ (chartAt E (i a)).source) :
    chartDifferential F E i a x =
      (preferredToChart hm).toLinearMap.comp ((modelDifferential F E i x).comp
        (preferredToChart ha).symm.toLinearMap) := by
  rfl

omit [TopologicalSpace X] in
include hc in
theorem chartDifferential_along_fibre {a x : X}
    (hm : i x ∈ (chartAt E (i a)).source) :
    chartDifferential E D p (i a) (i x) =
      (modelDifferential E D p (i x)).comp (preferredToChart hm).symm.toLinearMap := by
  ext v
  simp only [chartDifferential, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hc x, hc a]
  rw [tangentCoordChange_self (by simp)]
  rfl

include hi hp hc in
theorem chartDifferential_comp_of_constant {a x : X}
    (ha : x ∈ (chartAt F a).source) (hm : i x ∈ (chartAt E (i a)).source) :
    (chartDifferential E D p (i a) (i x)).comp (chartDifferential F E i a x) = 0 := by
  rw [chartDifferential_along_fibre hc hm, chartDifferential_eq ha hm]
  ext v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  change (modelDifferential E D p (i x))
    ((preferredToChart hm).symm ((preferredToChart hm)
      ((modelDifferential F E i x) ((preferredToChart ha).symm v)))) = 0
  rw [LinearEquiv.symm_apply_apply]
  exact congrFun (congrArg DFunLike.coe (modelDifferential_comp_of_constant hi hp hc x)) _

variable (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) i x))
  (hsur : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p (i x)))

include hinj in
theorem injective_chartDifferential {a x : X}
    (ha : x ∈ (chartAt F a).source) (hm : i x ∈ (chartAt E (i a)).source) :
    Injective (chartDifferential F E i a x) := by
  rw [chartDifferential_eq ha hm]
  exact (preferredToChart hm).injective.comp ((hinj x).comp (preferredToChart ha).symm.injective)

omit [TopologicalSpace X] in
include hc hsur in
theorem surjective_chartDifferential_along_fibre {a x : X}
    (hm : i x ∈ (chartAt E (i a)).source) :
    Surjective (chartDifferential E D p (i a) (i x)) := by
  rw [chartDifferential_along_fibre hc hm]
  exact (hsur x).comp (preferredToChart hm).symm.surjective

end ComplexGeometry
