module

import ComplexGeometry.Surface.Normalization.Local.HypersurfaceRestriction
import ComplexGeometry.Surface.Normalization.FiniteNormalization
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Local normalization at a point of a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}

theorem exists_germ_normalization (d : finrank ℂ E = 2)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) :
    ∃ (U : Opens X) (hx : x ∈ U) (_ : T2Space U)
      (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B)
      (_ : IsManifold 𝓘(ℂ) ∞ B) (_ : T2Space B) (i : B → U)
      (_ : IsCurveNormalization E ((Subtype.val : U → X) ⁻¹' S) i),
      IsAnalyticHypersurface E ((Subtype.val : U → X) ⁻¹' S) ∧
      ∀ y : U, y ≠ ⟨x,hx⟩ → y.val ∈ S →
        IsHolomorphicSliceAt ℂ ℂ E ((Subtype.val : U → X) ⁻¹' S) y := by
  obtain ⟨U,hx,hU,ha,ho⟩ := exists_isolated_hypersurface_neighborhood d hf hn hs
  let b : U := ⟨x,hx⟩
  have hv (y : U) (hy : y ≠ b) := ho y (fun he ↦ hy (Subtype.ext he))
  obtain ⟨B,hb,hc,hm,ht,i,hi⟩ := ha.exists_normalization_of_finite d (by
    apply (Set.finite_singleton b).subset
    intro y hy
    exact of_not_not fun hn ↦ hy.2 (hv y hn hy.1))
  exact ⟨U,hx,hU,B,hb,hc,hm,ht,i,hi,ha,hv⟩

end ComplexGeometry
