module

import ComplexGeometry.Curve.Map.GenusOne
public import ComplexGeometry.Curve.RiemannRoch.Basic
import ComplexGeometry.Manifold.Chart.ChartDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Submersions through an intermediate curve over a genus-one base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {r : C → B} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (hs : Surjective r) (hb : curveGenus B = 1)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q) (hqs : Surjective q)

include hr hs hb hq hqs in
/-- Both arrows of a surjective holomorphic factorization must be
submersions when their composite is a submersion. In this case the
condition on the second arrow is just the genus of the middle curve. -/
theorem surjective_mfderiv_comp_iff_genus_one :
    (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (r ∘ q) x)) ↔
      curveGenus C = 1 ∧ ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) q x) := by
  have he (x : X) :
      Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (r ∘ q) x) ↔
        Surjective ((mfderiv 𝓘(ℂ) 𝓘(ℂ) r (q x)) ∘ (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) q x)) := by
    rw [mfderiv_comp x ((hr _).mdifferentiableAt (by simp)) ((hq x).mdifferentiableAt (by simp))]
    rfl
  rw [curveGenus_eq_one_iff_surjective_mfderiv hr hs hb]
  refine ⟨fun h ↦ ?_,fun h x ↦ (he x).mpr ((h.1 (q x)).comp (h.2 x))⟩
  have h' (c : C) : Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) r c) := by
    obtain ⟨x,rfl⟩ := hqs c
    exact ((he x).mp (h x)).of_comp
  refine ⟨h',fun x y ↦ ?_⟩
  have hi : Injective (modelDifferential ℂ ℂ r (q x)) :=
    LinearMap.injective_iff_surjective.mpr (h' (q x))
  obtain ⟨v,hv⟩ := (he x).mp (h x) (mfderiv 𝓘(ℂ) 𝓘(ℂ) r (q x) y)
  exact ⟨v,hi hv⟩

end ComplexGeometry
