module

import ComplexGeometry.LineBundle.Chern.Operations
import ComplexGeometry.LineBundle.Continuous.FlatPullback
public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Chern.Basic

/-!
# The first Chern class vanishes along a continuous lift to nonzero vectors
-/

public section

open Function Set TopologicalSpace ANNS.CousinData
open ANNS.AlgebraicTopology ANNS.ChapterII.ContinuousAtlas
open Bundle FiberBundle
open scoped Topology ContDiff Manifold

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Y]
  (L : LineCocycle E M ι)

theorem gaugeRelated_of_lift (f : C(Y,M)) (s : ∀ y, L.bundleCore.Fiber (f y))
    (hc : Continuous (fun y ↦ (⟨f y, s y⟩ : TotalSpace ℂ L.bundleCore.Fiber)))
    (hn : ∀ y, s y ≠ 0) :
    GaugeRelated ((trivial E M).continuousCocycle.pullback f) (L.continuousCocycle.pullback f) := by
  let t (i : ι) (y : Y) : ℂ := L.factor (L.indexAt (f y)) i (f y) * (show ℂ from s y)
  have ht (i : ι) (y : Y) (hy : f y ∈ L.domain i) : t i y ≠ 0 :=
    mul_ne_zero (L.factor_ne_zero (L.mem_domain _) hy) (hn y)
  have he (i : ι) : ContinuousOn (t i) (f ⁻¹' L.domain i) := by
    let e := L.bundleCore.localTriv i
    have hmap : MapsTo (fun y ↦ (⟨f y, s y⟩ : TotalSpace ℂ L.bundleCore.Fiber))
        (f ⁻¹' L.domain i) e.source := fun _ h ↦ h
    exact (e.continuousOn.comp hc.continuousOn hmap).snd
  let D : Change ((trivial E M).continuousCocycle.pullback f)
      (L.continuousCocycle.pullback f) ι :=
    { W i := f ⁻¹' L.domain i
      opened i := (L.domain i).isOpen.preimage f.continuous
      cover y := ⟨_, L.mem_domain (f y)⟩
      l := fun _ ↦ ()
      r := id
      left := fun _ _ _ ↦ Opens.mem_top _
      right := fun _ _ h ↦ h
      ψ i := asUnit ∘ t i
      cont i := continuousOn_asUnit (he i) (ht i) }
  apply gauge_of_change D
  apply D.compatible_iff.mpr
  intro i j y hi hj
  change f y ∈ L.domain i at hi
  change f y ∈ L.domain j at hj
  apply Units.ext
  change ((asUnit (t i y) * (trivial E M).continuousCocycle.transition () () (f y) : ℂˣ)).val =
    (L.continuousCocycle.transition i j (f y) * asUnit (t j y)).val
  rw [Units.val_mul, Units.val_mul, asUnit_val (ht i y hi), asUnit_val (ht j y hj),
    L.continuousCocycle_val hi hj, (trivial E M).continuousCocycle_val
      (Opens.mem_top _) (Opens.mem_top _)]
  change t i y * 1 = _
  rw [mul_one]
  unfold t
  rw [L.comp _ j i _ (L.mem_domain _) hj hi, mul_assoc]

variable [T2Space M] [ParacompactSpace M] [T2Space Y] [ParacompactSpace Y]

theorem pullback_firstChern_eq_zero_of_lift (f : C(Y,M)) (s : ∀ y, L.bundleCore.Fiber (f y))
    (hc : Continuous (fun y ↦ (⟨f y, s y⟩ : TotalSpace ℂ L.bundleCore.Fiber)))
    (hn : ∀ y, s y ≠ 0) :
    singularPullback ℤ f 2 L.firstChern = 0 := by
  have h := (gaugeRelated_pullback L.centeredIso.gaugeRelated f).trans
    (L.gaugeRelated_of_lift f s hc hn).symm
  have h0 := congrArg (singularPullback ℤ f 2) (firstChern_trivial E M)
  rw [map_zero, firstChern_eq_singularChern] at h0
  let g : TopCat.of Y ⟶ TopCat.of M := TopCat.ofHom f
  have ht := singularChern_pull g (trivial E M).continuousCocycle
  have hl := singularChern_pull g L.centered.continuousCocycle
  refine hl.symm.trans (Eq.trans ?_ (ht.trans h0))
  unfold singularChern
  exact congrArg _ ((chern_eq_iff_gauge (X := TopCat.of Y) _ _).mpr h)

end ComplexGeometry.LineCocycle
