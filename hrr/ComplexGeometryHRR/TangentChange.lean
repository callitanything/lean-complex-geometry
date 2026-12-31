module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Tangent bundles for two linearly related systems of charts

If the preferred charts of two manifold structures on one space differ by a fixed linear
equivalence, the same linear equivalence on the fibers is continuous on tangent bundles.
-/

noncomputable section
namespace IndexInterop

open Bundle Set
open scoped Manifold ContDiff Topology

variable {X H₁ H₂ : Type*} [TopologicalSpace X] [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [ChartedSpace H₁ X] [IsManifold 𝓘(ℂ, H₁) 1 X]
  [ChartedSpace H₂ X] [IsManifold 𝓘(ℂ, H₂) 1 X] (f : H₁ ≃L[ℂ] H₂)
  (hf : ∀ x : X, chartAt H₂ x = (chartAt H₁ x).transHomeomorph f.toHomeomorph)

omit [IsManifold 𝓘(ℂ, H₁) 1 X] [IsManifold 𝓘(ℂ, H₂) 1 X] [ChartedSpace H₁ X]
  [ChartedSpace H₂ X] in
/-- Coordinates of a chart changed twice by linear equivalences. -/
theorem transHomeomorph_symm_trans {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : OpenPartialHomeomorph X H) (e : H ≃L[ℂ] H₁) (e' : H ≃L[ℂ] H₂) :
    (c.transHomeomorph e.toHomeomorph).transHomeomorph (e.symm.trans e').toHomeomorph =
      c.transHomeomorph e'.toHomeomorph := by
  rw [OpenPartialHomeomorph.transHomeomorph_transHomeomorph]
  exact congrArg c.transHomeomorph (Homeomorph.ext fun v ↦ congrArg e' (e.symm_apply_apply v))

include hf

/-- Linearly related charts have conjugate transition maps of the tangent bundles. -/
theorem tangentCoordChange_linear {x y z : X} (hz : z ∈ (chartAt H₁ x).source)
    (hy : z ∈ (chartAt H₁ y).source) (v : H₁) :
    tangentCoordChange 𝓘(ℂ, H₂) x y z (f v) = f (tangentCoordChange 𝓘(ℂ, H₁) x y z v) := by
  have h₁ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, H₁)) (x := x) (y := y) (z := z)
    (by simpa using ⟨hz, hy⟩)
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h₁
  have h₂ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, H₂)) (x := x) (y := y) (z := z)
    (by simpa [hf] using ⟨hz, hy⟩)
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h₂
  have hp : extChartAt 𝓘(ℂ, H₂) x z = f (extChartAt 𝓘(ℂ, H₁) x z) := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id, hf]
    rfl
  have hc : (extChartAt 𝓘(ℂ, H₂) y ∘ (extChartAt 𝓘(ℂ, H₂) x).symm) ∘ f =
      f ∘ (extChartAt 𝓘(ℂ, H₁) y ∘ (extChartAt 𝓘(ℂ, H₁) x).symm) := by
    funext u
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id, hf]
    change f (chartAt H₁ y ((chartAt H₁ x).symm (f.symm (f u)))) = _
    rw [f.symm_apply_apply]
  rw [hp] at h₂
  have hl := h₂.comp _ f.hasFDerivAt
  rw [hc] at hl
  exact congrArg (fun A : H₁ →L[ℂ] H₂ ↦ A v) (hl.unique (f.hasFDerivAt.comp _ h₁))

/-- The linear equivalence between the models is continuous on tangent bundles. -/
theorem continuous_tangentChange : Continuous (fun z : TangentBundle 𝓘(ℂ, H₁) X ↦
    (⟨z.proj, f z.snd⟩ : TangentBundle 𝓘(ℂ, H₂) X)) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  have hp : ContinuousAt (fun z : TangentBundle 𝓘(ℂ, H₁) X ↦ z.proj) z₀ :=
    (FiberBundle.continuous_proj H₁ (TangentSpace 𝓘(ℂ, H₁))).continuousAt
  refine (FiberBundle.continuousAt_totalSpace H₂ _).mpr ⟨hp, ?_⟩
  have h₁ := ((FiberBundle.continuousAt_totalSpace H₁
    (fun z : TangentBundle 𝓘(ℂ, H₁) X ↦ z)).mp (continuousAt_id (x := z₀))).2
  refine (f.continuous.continuousAt.comp h₁).congr ?_
  filter_upwards [hp ((chartAt H₁ z₀.proj).open_source.mem_nhds (mem_chart_source H₁ z₀.proj))]
    with z hz
  have h := tangentCoordChange_linear f hf (x := z.proj) (y := z₀.proj) (z := z.proj)
    (mem_chart_source H₁ z.proj) hz z.snd
  exact h.symm

end IndexInterop
