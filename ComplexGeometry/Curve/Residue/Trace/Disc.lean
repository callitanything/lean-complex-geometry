module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Coordinate discs on a curve

A disc in the chart at a point and the complement of the point cover the curve.
-/

@[expose] public noncomputable section

open TopologicalSpace Set Metric

namespace ComplexGeometry.ResidueTrace

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The coordinate disc of radius `R` about `p`. -/
def coordinateDisc (p : M) (R : ℝ) : Opens M :=
  ⟨(chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' ball (chartAt ℂ p p) R,
    (chartAt ℂ p).isOpen_inter_preimage isOpen_ball⟩

variable [T1Space M]

/-- The complement of a point. -/
def pointComplement (p : M) : Opens M := ⟨{p}ᶜ,isOpen_compl_singleton⟩

theorem coordinateDisc_sup_pointComplement {p : M} {R : ℝ} (hR₀ : 0 < R) : coordinateDisc p R ⊔ pointComplement p = ⊤ := by
  ext x
  refine ⟨fun _ ↦ trivial,fun _ ↦ ?_⟩
  by_cases hx : x = p
  · subst hx
    exact Or.inl ⟨mem_chart_source ℂ x,mem_ball_self hR₀⟩
  · exact Or.inr hx

end ComplexGeometry.ResidueTrace
