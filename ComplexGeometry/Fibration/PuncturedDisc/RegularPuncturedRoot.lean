module

public import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscTube
public import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscTransport
public import ComplexGeometry.Fibration.LocalProduct.RegularProducts
public import ComplexGeometry.Fibration.Connected.GeneralFibres
public import ComplexGeometry.Fibration.Curve.CurveSurjection

/-!
# A root of the projection over the regular punctured disc
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace UpperDisc

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {f : X → ℂ} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
  (hr : range f = Metric.ball (0 : ℂ) 1)

include hr

/-- Ehresmann's local products are used only away from zero. -/
theorem exists_continuous_root_on_tube [T2Space X] [PreconnectedSpace X]
    (hp : IsProperMap (Set.rangeFactorization f))
    (hd : ∀ x, f x ≠ 0 → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) :
    ∃ (n : ℕ) (hn : 0 < n) (r : C(fibreTube hf.continuous disc,disc)),
      power hn ∘ r = tubeProjection hf.continuous disc ∧
      ∀ y, IsPathConnected (r ⁻¹' {y}) := by
  let U := fibreTube hf.continuous disc
  let p := tubeProjection hf.continuous disc
  have hsm := contMDiff_tubeProjection hf disc
  have hs : Surjective p := surjective_tubeProjection_of_subset_range hf.continuous
    (disc_subset_range hr)
  have hpr : IsProperMap p := isProperMap_tubeProjection_of_subset_range hf.continuous
    (disc_subset_range hr) hp
  let : PathConnectedSpace U := (isAnalyticComplement_tube hf hr).pathConnected (nonempty_tube hf hr)
  let : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace E U
  let : LocallyCompactSpace disc := disc.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := sigmaCompactSpace_of_properMap hpr
  let := infinite_curve disc
  have ho := isOpenMap_of_surjective_to_curve hsm hs
  have hl := hasLocalProducts_of_submersion hsm hpr hs fun x ↦
    surjective_mfderiv_tubeProjection hf x (hd x.val x.property.1)
  exact exists_root_with_pathConnected_fibres hpr ho hs hl

end UpperDisc

end ComplexGeometry
