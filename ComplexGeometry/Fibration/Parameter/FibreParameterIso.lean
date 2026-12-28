module

public import ComplexGeometry.Fibration.VerticalDivisor.FibreDivisorSection
public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame
public import ComplexGeometry.Divisor.Weight.WeightedFrame

/-!
# The pullback of a parameter as an equation of the full fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)

open CurveDivisor

variable {U : Opens B} {t : HolomorphicFunction ℂ U}
  (hU : U ≤ domain (point b) b) (ht : ∀ z : U, t z = curveParameter b z.val)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
include hU ht in
theorem exists_fibreParameterIso :
    ∃ e : (LineCocycle.trivial E (fibreTube hp.continuous U)).Iso
        (((line (point b)).pullback hp).restrict (fibreTube hp.continuous U)),
      e.sectionsEquiv (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) =
        ((line (point b)).pullback hp).toOpen (fibreTube hp.continuous U)
          (fibreDivisorSection hp b) := by
  classical
  obtain ⟨w,hw,he⟩ := exists_pullback_frame hp (point b) (point_nonneg b) hU ht
  have hh : (point b b).toNat = 1 := by simp [point,locallyFinsuppWithin.single_apply]
  rw [hh,pow_one] at he
  let P := ((line (point b)).pullback hp).restrict (fibreTube hp.continuous U)
  let e : (LineCocycle.trivial E (fibreTube hp.continuous U)).Iso P :=
    ⟨P.sectionsEquivHom w,hw⟩
  refine ⟨e,?_⟩
  rw [fibreDivisorSection,he]
  exact Subtype.ext (funext fun x ↦ mul_comm _ _)

end ComplexGeometry
