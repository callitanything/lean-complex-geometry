module

public import ComplexGeometryHRR.StructureTodd
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Coordinates
public import ANNS.ChapterIII.TangentBundleObject

@[expose] public section

/-! Coordinate regularity for an arbitrary complex Banach-valued map. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ANNS.ChapterIII.ComplexGeometry
open TopologicalSpace IsManifold
open scoped ContDiff Manifold
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The transferred atlas tests the same Banach-valued complex germ. -/
theorem good_iff_banach (f : X → F) (x : X) :
    (coordinateAtlas E X e).Good f x ↔ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f x := by
  rw [← analyticAt_symm_chart_iff x (mem_chart_source E x)]
  change AnalyticAt ℂ ((f ∘ (chartAt E x).symm) ∘ e.symm) (e (chartAt E x x)) ↔ _
  constructor
  · intro h
    have h' := h.comp (e.analyticAt (chartAt E x x))
    simpa only [Function.comp_assoc, e.symm_comp_self, Function.comp_id] using h'
  · intro h
    exact h.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)

end IndexInterop
