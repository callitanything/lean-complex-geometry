module

import ComplexGeometry.Fibration.Stein.ComponentCoordinate
import ComplexGeometry.Fibration.Stein.CurveQuotientAtlas
import ComplexGeometry.Fibration.Curve.CurveMapDescent
public import ComplexGeometry.Fibration.Stein.CurveQuotientChart
public import ComplexGeometry.Topology.Map.Components.FiberComponentSpace
import ComplexGeometry.Topology.Covering.Quotient.QuotientCoordinate

/-!
# A complex atlas on the space of fiber components of a proper open map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace FiberComponentSpace

open Topology Metric

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (ho : IsOpenMap p)

variable [T2Space X]

include hp hpr ho

theorem exists_quotient_chart (z : FiberComponentSpace p) :
    ∃ a : OpenPartialHomeomorph (FiberComponentSpace p) ℂ,
      z ∈ a.source ∧ IsCurveQuotientChart E (project p) a := by
  obtain ⟨x,rfl⟩ := surjective_project p z
  obtain ⟨U,hx,hs,F,hF,hoF,_,he⟩ := exists_component_coordinate hp hpr ho x
  obtain ⟨a,ha,_,heq⟩ := exists_quotient_coordinate (isQuotientMap_project p) hs
    ⟨x,hx⟩ hF.continuous hoF he
  refine ⟨a,ha.symm.subset ⟨x,hx,rfl⟩,U,ha.symm ▸ hs,?_⟩
  rw [funext heq]
  exact ⟨hF,hoF⟩

theorem isOpenMap_project : IsOpenMap (project p) :=
  isOpenMap_of_curve_quotient_charts (exists_quotient_chart hp hpr ho)

/-- Both maps in the factorization are holomorphic for the same atlas. -/
theorem exists_curve_atlas :
    ∃ _ : ChartedSpace ℂ (FiberComponentSpace p), IsManifold 𝓘(ℂ) ∞ (FiberComponentSpace p) ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (project p) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (base p) := by
  obtain ⟨c,hm,hπ⟩ := exists_atlas_of_curve_quotient_charts
    (exists_quotient_chart hp hpr ho) (surjective_project p) (continuous_project p)
  exact ⟨c,hm,hπ,contMDiff_of_comp_open_curve hπ (isOpenMap_project hp hpr ho)
    (surjective_project p) (g := base p) hp⟩

end FiberComponentSpace

end ComplexGeometry
