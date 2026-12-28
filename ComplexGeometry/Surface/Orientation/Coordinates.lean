module

public import ComplexGeometry.Topology.Orientation.Product.PlaneOrientation
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Derivative

/-!
# Reading a complex surface orientation in two complex coordinates
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Module Set Function
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.Singular

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : finrank ℂ E = 2) (e : E ≃L[ℂ] ℂ × ℂ)

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem map_planeOrientation {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E ≃L[ℝ] H) :
    Orientation.map (Fin 4) (L.symm.trans (e.restrictScalars' ℝ)).toLinearEquiv
      (Orientation.map (Fin 4) L.toLinearEquiv
        (Orientation.reindex ℝ E (finCongr (by rw [hd])) (complexOrientation E))) =
      holomorphicPlaneOrientation := by
  have he : L.toLinearEquiv.trans (L.symm.trans (e.restrictScalars' ℝ)).toLinearEquiv =
      e.toLinearEquiv.restrictScalars ℝ := by
    apply LinearEquiv.ext
    intro x
    change (e.restrictScalars' ℝ) (L.symm (L x)) = e x
    rw [ContinuousLinearEquiv.coe_restrictScalars', L.symm_apply_apply]
  rw [← Orientation.map_trans, he, Orientation.map_reindex,
    LinearEquiv.map_complexOrientation, Orientation.reindex_finCongr_reindex_finCongr,
    holomorphicPlaneOrientation_eq]

/-- A holomorphic surface chart with ordered complex coordinates. -/
def planeChart (x : X) : OpenPartialHomeomorph X (ℂ × ℂ) :=
  (chartAt E x).transHomeomorph e.toHomeomorph

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem mem_planeChart (x : X) : x ∈ (planeChart e x).source := by
  rw [planeChart, OpenPartialHomeomorph.transHomeomorph_source]
  exact mem_chart_source E x

section

variable {Y H : Type} [TopologicalSpace Y] [T1Space Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem read_orientedChart (φ : OpenPartialHomeomorph Y H) {x : Y} (hx : x ∈ φ.source)
    (ν : Orientation ℝ H (Fin 4)) (hH : finrank ℝ H = 4) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun y : φ.source => φ y - φ x, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, H)) (φ.preimage_sub_zero_subset hx) 4
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ 4).symm
          (φ.localOrientationOfOrientedChart (n := 3) hx ν hH)).val =
      (ν.localOrientation (n := 3) hH).val := by
  have hσ : ((ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ H : H →L[ℝ] H)).comp
      ((⟨fun y => y - φ x, by fun_prop⟩ : C(H,H)).comp φ.sourceRestrict)) =
      (⟨fun y : φ.source => φ y - φ x, φ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(φ.source,H)) :=
    ContinuousMap.ext fun y => congrArg (fun w => w - φ x) (φ.sourceRestrict_apply y)
  have hφ := φ.localHomologyMap_chart_localOrientationOfOrientedChart (n := 3) hx
    (ContinuousLinearEquiv.refl ℝ H) ν hH hH (by rw [hσ]; exact φ.preimage_sub_zero_subset hx)
  simp only [hσ] at hφ
  have hi : (ContinuousLinearEquiv.refl ℝ H).toLinearEquiv = LinearEquiv.refl ℝ H := rfl
  simpa only [hi, Orientation.map_refl, Equiv.refl_apply] using hφ

end

include hd in
theorem planeChart_localOrientation (x : X) :
    let φ := planeChart e x
    let hx := mem_planeChart e x
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun y : φ.source => φ y - φ x, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, ℂ × ℂ)) (φ.preimage_sub_zero_subset hx) 4
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ 4).symm
          (complexFundamentalOrientation X (r := 1) hd x)).val =
      (holomorphicPlaneOrientation.localOrientation (n := 3) real_dimension_plane).val := by
  let H := EuclideanSpace ℝ (Fin 4)
  have hH : finrank ℝ H = 4 := by simp [H]
  have hE : finrank ℝ E = 4 := real_dimension_of_complex (r := 1) hd
  let L : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (hE.trans hH.symm)
  let χ := (chartAt E x).transHomeomorph (𝓘(ℝ,E).toHomeomorph.trans L.toHomeomorph)
  have hx : x ∈ χ.source := by
    rw [show χ.source = _ from OpenPartialHomeomorph.transHomeomorph_source _ _]
    exact mem_chart_source E x
  let ν : Orientation ℝ E (Fin 4) :=
    Orientation.reindex ℝ E (finCongr (by rw [hd])) (complexOrientation E)
  let o := (complexManifoldOrientation E X).reindex (finCongr (show 2 * finrank ℂ E = 4 by rw [hd]))
  have ho : o.orientationAt x = ν := by
    dsimp only [o]
    rw [Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation]
    rfl
  have hu : complexFundamentalOrientation X (r := 1) hd x =
      χ.localOrientationOfOrientedChart (n := 3) hx (Orientation.map (Fin 4) L.toLinearEquiv ν)
        hH := by
    rw [complexFundamentalOrientation, Manifold.Orientation.toHomologicalOrientation_apply]
    exact localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      (n := 3) o hE x ho L hH hx
  dsimp only
  rw [hu, ← map_planeOrientation hd e L]
  apply χ.localHomologyMap_of_eqOn_continuousLinearEquiv_comp (n := 3) hx
    (L.symm.trans (e.restrictScalars' ℝ)) _ _ hH real_dimension_plane
    (read_orientedChart χ hx _ hH) (planeChart e x) _ _ (mem_planeChart e x)
  · simp only [planeChart, χ, OpenPartialHomeomorph.transHomeomorph_source]
  · intro y _
    change e (chartAt E x y) = (e.restrictScalars' ℝ) (L.symm (L (chartAt E x y)))
    rw [ContinuousLinearEquiv.coe_restrictScalars', L.symm_apply_apply]

theorem real_det_pos_plane {A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} (hA : Bijective A) :
    0 < (A.restrictScalars ℝ).det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_pos]
  exact (LinearEquiv.ofBijective (A : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) hA).isUnit_det'.ne_zero

include hd in
/-- A pair of complex functions with an invertible differential at an isolated common
zero reads the homological orientation there as the product orientation. -/
theorem surface_localOrientation {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U)
    (hUs : U ⊆ (chartAt E x).source) (σ : C(U,ℂ × ℂ))
    (hz : σ ⁻¹' {0} ⊆ {⟨x,hx⟩}) (h0 : σ ⟨x,hx⟩ = 0)
    {H : E → ℂ × ℂ} (hH : ∀ y : U, H (chartAt E x y) = σ y)
    {A : E →L[ℂ] (ℂ × ℂ)} (hA : HasFDerivAt H A (chartAt E x x)) (ha : Bijective A) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ hz 4
        ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ 4).symm
          (complexFundamentalOrientation X (r := 1) hd x)).val =
      (holomorphicPlaneOrientation.localOrientation (n := 3) real_dimension_plane).val := by
  let e := (LinearEquiv.ofBijective (A : E →ₗ[ℂ] (ℂ × ℂ)) ha).toContinuousLinearEquiv
  have hs : U ⊆ (planeChart e x).source := by
    rw [planeChart, OpenPartialHomeomorph.transHomeomorph_source]
    exact hUs
  have hH' : ∀ y : U, (H ∘ e.symm) (planeChart e x y) = σ y := by
    intro y
    change H (e.symm (e (chartAt E x y))) = σ y
    rw [e.symm_apply_apply, hH]
  have hA' : HasFDerivAt (H ∘ e.symm) (A.comp e.symm.toContinuousLinearMap)
      (planeChart e x x) := by
    refine HasFDerivAt.comp _ ?_ e.symm.hasFDerivAt
    change HasFDerivAt H A (e.symm (e (chartAt E x x)))
    rw [e.symm_apply_apply]
    exact hA
  have hp := real_det_pos_plane (A := A.comp e.symm.toContinuousLinearMap)
    (ha.comp e.symm.bijective)
  rw [localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul (n := 3)
    real_dimension_plane (planeChart e x) hU hx hs _ (planeChart_localOrientation hd e x)
    σ hz h0 hH' (hA'.restrictScalars ℝ) hp.ne', sign_pos hp]
  simp

end ComplexGeometry.Singular
