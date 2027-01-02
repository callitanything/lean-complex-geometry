module

public import ComplexGeometry.Topology.Orientation.Product.PlaneOrientation
import ComplexGeometry.Curve.Euler.CurvePointClass
public import ComplexGeometry.LineBundle.Euler.DefiningEuler
public import ComplexGeometry.Topology.Cohomology.Linear.RetractClass
public import ComplexGeometry.Topology.Cohomology.Support.SupportedCup
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import ComplexGeometry.Topology.Orientation.Product.ProductCoordinates

/-!
# Local evaluation of the Euler class against a class from a smooth curve
-/

public section

open CategoryTheory TauCeti Set Function Module Filter
open scoped Manifold ContDiff MonoidalCategory TensorProduct Topology TauCeti.ComplexManifold

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.LineCocycle.IsDefiningSection

open Singular Singular.Supported

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {M : ModuleCat.{0} ℤ}
  (μ : M ⊗ integerCoefficients.{0} ⟶ M) (hμ : ∀ x : M, μ (x ⊗ₜ (1 : ULift.{0} ℤ)) = x)
  {U : Set X} {f : C(B,X)} {L : LineCocycle E X ι} {s : L.sections}
  (hs : IsDefiningSection s (range f)) (hu : range f ⊆ U)
  (r : C(U,B)) (hr : LeftInverse r (intoSubset f hu)) {b : B}

include hμ in
theorem localEval_of_planeChart {Y : Type} [TopologicalSpace Y] {y : Y}
    (j : C(Y,U)) (hj : j ⁻¹' {intoSubset f hu b} ⊆ {y})
    (o : LocalOrientation U (intoSubset f hu b) 4) (o' : LocalOrientation Y y 4)
    (hoj : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hj 4 o'.val = o.val)
    (z t : C(Y,ℂ)) (hb : ∀ w, r (j w) ∈ (chartAt ℂ b).source)
    (hz : ∀ w, z w = chartAt ℂ b (r (j w)) - chartAt ℂ b b)
    {k : ι} (hk : ∀ w, (j w).val ∈ L.domain k)
    (ht : ∀ w, t w = L.coeff s.val k (j w).val)
    (hn : (z.prodMk t) ⁻¹' {0} ⊆ {y})
    (ho : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (z.prodMk t) hn 4 o'.val =
      (holomorphicPlaneOrientation.localOrientation (n := 3) real_dimension_plane).val)
    (v : Supported {b} M 2) :
    localEval o
      (cup μ (show 2 + 2 = 4 from rfl) (isClosed_singleton.preimage r.continuous)
        ((isCompact_range f.continuous).isClosed.preimage continuous_subtypeVal)
        (preimage_inter_range f hu r hr b) (fromPoint r v) (Supported.restrict U hs.relativeEuler)) =
      localEval (complexHomologicalOrientation B b) v := by
  obtain ⟨a,ha⟩ := (bijective_localEval (x := (0 : ℂ)) (M := M) (chartAt ℂ (0 : ℂ))
    (mem_chart_source ℂ 0) Complex.finrank_real_complex
    (Complex.orientation.localOrientation Complex.finrank_real_complex)).2
    (localEval (complexHomologicalOrientation B b) v)
  have hz' : MapsTo z (j ⁻¹' (r ⁻¹' {b}))ᶜ {0}ᶜ := by
    intro w hw h
    rw [mem_singleton_iff, hz, sub_eq_zero] at h
    exact hw ((chartAt ℂ b).injOn (hb w) (mem_chart_source ℂ b) h)
  have ht' : MapsTo t (j ⁻¹' (Subtype.val ⁻¹' range f))ᶜ {0}ᶜ := by
    intro w hw h
    rw [mem_singleton_iff, ht] at h
    exact hw ((hs.equation (hk w)).zero_iff.mp h)
  refine (localEval_cup_of_pair μ (show 2 + 2 = 4 from rfl)
    (isClosed_singleton.preimage r.continuous)
    ((isCompact_range f.continuous).isClosed.preimage continuous_subtypeVal)
    (preimage_inter_range f hu r hr b) j hj o o' hoj
    (holomorphicPlaneOrientation.localOrientation (n := 3) real_dimension_plane) z t hz' ht'
    hn ho _ _ a (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) ?_ ?_
    ).trans ?_
  · unfold fromPoint
    erw [← Supported.pullback_comp]
    exact pullback_curvePoint_eq v a ha (r.comp j) (fun _ h ↦ h) hb z hz' hz
  · unfold Supported.restrict
    erw [← Supported.pullback_comp]
    exact hs.pullback_relativeEuler (⟨fun w ↦ (j w).val, continuous_subtypeVal.comp j.continuous⟩ : C(Y,X))
      (fun _ h ↦ h) hk t ht ht'
  · simpa only [complZeroPairCross_def] using (localEval_plane_product μ hμ a).trans ha

end ComplexGeometry.LineCocycle.IsDefiningSection
