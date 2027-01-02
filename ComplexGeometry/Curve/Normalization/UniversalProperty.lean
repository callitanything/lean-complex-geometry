module

import ComplexGeometry.AnalyticSet.Regular.DiscreteAnalyticCurve
import ComplexGeometry.Surface.Normalization.Local.PuncturedSupport
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.Basic
import ComplexGeometry.Curve.Normalization.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Lifting nonconstant holomorphic curves to the normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] {A : Type} [TopologicalSpace A]
  [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A] {f : A → X} {a : A}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)

include h hf

theorem existsUnique_lift_of_isolated [T2Space X] (hz : IsAnalyticHypersurface E S)
    (d : Module.finrank ℂ E = 2) (hs : ∀ a, f a ∈ S)
    (hn : ∀ a, ∀ᶠ z in 𝓝[≠] a, f z ≠ f a) :
    ∃! g : A → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ i ∘ g = f := by
  apply h.existsUnique_lift hf hs
  intro c
  have hr := hz.eventually_slice_surface d (f c)
  rw [eventually_nhdsWithin_iff] at hr
  filter_upwards [((hf c).continuousAt.eventually hr).filter_mono nhdsWithin_le_nhds,
    hn c] with z h₁ h₂
  exact h₁ h₂ (hs z)

theorem existsUnique_lift_of_nonconstant [T2Space X] [PreconnectedSpace A]
    (hz : IsAnalyticHypersurface E S) (d : Module.finrank ℂ E = 2)
    (hs : ∀ a, f a ∈ S) (hn : ∃ a b, f a ≠ f b) :
    ∃! g : A → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ i ∘ g = f :=
  h.existsUnique_lift_of_isolated hf hz d hs (eventually_ne_of_nonconstant_curve hf hn)

end IsCurveNormalization

end ComplexGeometry
