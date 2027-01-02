module

public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import ComplexGeometry.AnalyticSet.AnalyticLoci
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.AnalyticSet.Basic

/-!
# Analytic zero locus of a map from a line bundle to the tangent bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} (L : LineCocycle E X ι)
  {V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y}

theorem isAnalyticSubset_tangent_map (hV : (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x)) :
    IsAnalyticSubset E {x | V x = 0} := by
  let W := fun x y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
    modelDifferential E E (chartAt E x) y (V y)
  have he (x : X) : ∀ᶠ y in 𝓝 x, V y = 0 ↔ W x y = 0 := by
    filter_upwards [(L.domain _).isOpen.eventually_mem (L.mem_domain x),
      (chartAt E x).open_source.eventually_mem (mem_chart_source E x)] with y hy ha
    dsimp only [W, modelDifferential]
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,E)) ha]
    change (V y : E) = 0 ↔ L.factor _ _ y • preferredToChart ha (V y) = 0
    rw [smul_eq_zero,or_iff_right (L.factor_ne_zero hy (L.mem_domain y))]
    exact ((preferredToChart ha).map_eq_zero_iff (x := (V y : E))).symm
  apply isAnalyticSubset_of_local_zero (F := E) _ (fun x _ ↦ ⟨W x,hV x,he x⟩)
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have hx' : W x x ≠ 0 := (he x).self_of_nhds.not.mp hx
  filter_upwards [he x,(hV x).continuousAt.eventually_ne hx'] with y hy hn
  exact hy.not.mpr hn

end ComplexGeometry.LineCocycle
