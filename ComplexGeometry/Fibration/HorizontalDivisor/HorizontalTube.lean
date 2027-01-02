module

import ComplexGeometry.Manifold.Open.OpenDifferential
import ComplexGeometry.LineBundle.Morphism.CompositionDifferential
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Restriction of a transverse horizontal divisor to a tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M F D ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} (s : L.sections)

theorem sectionDifferential_toOpen (W : Opens M) (x : W) :
    sectionDifferential (L.toOpen W s) x = sectionDifferential s x.val := by
  ext v
  rw [toOpen, sectionDifferential_pullback, modelDifferential_openVal, LinearMap.id_apply]

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace D] [ChartedSpace F D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ j)

theorem injective_mfderiv_tubeProjection
    (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) j y)) (W : Opens M)
    (y : fiberTube hj.continuous W) :
    Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (tubeProjection hj.continuous W) y) := by
  change Injective (modelDifferential F E (tubeProjection hj.continuous W) y)
  rw [modelDifferential_tubeProjection hj]
  exact hdj y.val

theorem surjective_sectionDifferential_tubeProjection
    (hds : ∀ y, Surjective (sectionDifferential s (j y))) (W : Opens M)
    (y : fiberTube hj.continuous W) :
    Surjective (sectionDifferential (L.toOpen W s) (tubeProjection hj.continuous W y)) := by
  rw [sectionDifferential_toOpen]
  exact hds y.val

include hj in
theorem mem_range_tubeProjection_of_section
    (hs : ∀ x, s.val x = 0 → x ∈ range j) (W : Opens M) (x : W) (hx : (L.toOpen W s).val x = 0) :
    x ∈ range (tubeProjection hj.continuous W) := by
  obtain ⟨y,hy⟩ := hs x.val hx
  exact ⟨⟨y, show j y ∈ W from hy.symm ▸ x.property⟩, Subtype.ext hy⟩

theorem injective_tubeProjection_of_injective (hjj : Injective j) (W : Opens M) :
    Injective (tubeProjection hj.continuous W) :=
  fun _ _ h ↦ Subtype.ext (hjj (congrArg Subtype.val h))

end LineCocycle

end ComplexGeometry
