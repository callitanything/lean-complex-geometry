module

import ComplexGeometry.Manifold.Flow.Period.PeriodStationary
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalField
public import Mathlib.Algebra.Module.ZLattice.Basic
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# Smoothness of a primitive fiber from a common lattice up to bounded rescaling
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)

variable [T2Space X]

/-- It suffices that the period groups of regular orbits contain a
rescaled fixed lattice. The nonzero scales need only be bounded above.
No orbit through a critical point is required. -/
theorem isDefiningSection_primitiveFiber_of_periods {i : κ} {b : B}
    (hi : b ∈ R.domain i) (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    {M : ℝ}
    (hb : ∀ᶠ c in 𝓝 b,
      (∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y)) →
      ∀ x, p x = c → ∃ (γ : ℂ → X) (a : ℂ),
        IsHolomorphicTrajectory (verticalField hp hs R U hU e i) γ ∧ γ 0 = x ∧
          a ≠ 0 ∧ ‖a‖ ≤ M ∧ ∀ v ∈ L, Periodic γ (a * v)) :
    IsDefiningSection (primitiveFiberSection hp hs b) (p ⁻¹' {b}) := by
  refine ⟨primitiveFiberSection_zero_iff hp hs b,?_⟩
  intro x hx
  have he := (primitiveFiberSection_zero_iff hp hs b x).mp hx
  subst b
  apply (verticalField_ne_zero_iff hp hs R U hU e hi).mp
  apply (holomorphic_verticalField hp hs R U hU e hi).ne_zero_of_frequent_periods L (M := M)
  have hD := (dense_regularValues_curve_of_isClosedMap hp hp.continuous.isClosedMap).preimage
    (isOpenMap_of_surjective_to_curve hp hs)
  have ht := (hp.continuous.continuousAt (x := x)).eventually
    (hb.and ((R.domain i).isOpen.eventually_mem hi))
  apply ((mem_closure_iff_frequently.mp (hD x)).and_eventually ht).mono
  rintro y ⟨hy,hc,hi'⟩
  exact ⟨verticalField_ne_zero_of_regular hp hs R U hU e hi' hy,hc hy y rfl⟩

end ComplexGeometry
