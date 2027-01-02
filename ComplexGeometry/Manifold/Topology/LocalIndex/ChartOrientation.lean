module

public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic

/-!
# The canonical orientation in the chart at the zero
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Module Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold ENat
namespace ComplexGeometry

namespace SurfaceIndex

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] {r : ℕ} (d : finrank ℂ E = r + 1)

theorem chart_comap (x : X) (o : HomologicalOrientation E E (2 * r + 2))
    (ho : o 0 = (Orientation.reindex ℝ E (finCongr (show 2 * finrank ℂ E = 2 * r + 2 by
      rw [d]; omega)) (complexOrientation E)).localOrientation (real_dimension_of_complex d)) :
    let U : TopologicalSpace.Opens X := ⟨(chartAt E x).source, (chartAt E x).open_source⟩
    let y : U := ⟨x, mem_chart_source E x⟩
    (o.comap (j := fun t : U ↦ chartAt E x t) (chartAt E x).isOpenEmbedding_restrict) y =
      ((complexFundamentalOrientation X d).comap U.isOpenEmbedding') y := by
  let := InnerProductSpace.rclikeToReal ℂ E
  let φ := chartAt E x
  let U : TopologicalSpace.Opens X := ⟨φ.source, φ.open_source⟩
  let hE := real_dimension_of_complex d
  let q := finCongr (show 2 * finrank ℂ E = 2 * r + 2 by rw [d]; omega)
  let om := (complexManifoldOrientation E X).reindex q
  have hx : x ∈ φ.source := mem_chart_source E x
  refine o.comap_apply_eq_of_localHomologyMap_chart_sub hE
    (complexFundamentalOrientation X d) φ U hx (Subset.refl _) ?_ φ.isOpenEmbedding_restrict
  rw [ho, complexFundamentalOrientation, Manifold.Orientation.toHomologicalOrientation_apply,
    localOrientationOfManifoldOrientation_eq]
  have hom : om.orientationAt x = Orientation.reindex ℝ E q (complexOrientation E) := by
    rw [Manifold.Orientation.orientationAt_reindex]
    exact congrArg (Orientation.reindex ℝ E q)
      (orientationAt_complexManifoldOrientation_eq_complexOrientation x)
  have hc : (ContinuousMap.ofClass ((ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E))).comp
      ((⟨fun y ↦ y - φ x, by fun_prop⟩ : C(E, E)).comp φ.sourceRestrict) =
      (⟨fun t ↦ φ t - φ x, φ.continuousOn.domRestrict.sub continuous_const⟩ : C(φ.source, E)) :=
    ContinuousMap.ext fun t ↦ by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, φ.sourceRestrict_apply]
      rfl
  have h := φ.localHomologyMap_chart_localOrientationOfOrientedChart hx
    (ContinuousLinearEquiv.refl ℝ E) (om.orientationAt x) hE hE (by
      rw [hc]
      intro z hz
      exact Subtype.ext (φ.injOn z.property hx (sub_eq_zero.mp hz)))
  have hrefl : (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv = LinearEquiv.refl ℝ E := rfl
  simp only [hc] at h
  simp only [hrefl, Orientation.map_refl] at h
  rw [← hom]
  exact h

end SurfaceIndex
end ComplexGeometry
