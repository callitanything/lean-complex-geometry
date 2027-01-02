module

public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import ComplexGeometry.Divisor.Hypersurface.Cohomology
import ComplexGeometry.Divisor.Structure.RestrictionBound
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Bounding sections on a smooth reduced curve using its normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {J : LineCocycle E X τ}

omit [ConnectedSpace X] in
theorem IsReducedSection.finrank_pullback_le (d : finrank ℂ E = 2)
    (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
    (hs : IsSmoothHypersurface ℂ E S) (L : LineCocycle E X τ) :
    finrank ℂ (L.pullback Y.holomorphic).sections ≤
      finrank ℂ L.sections + finrank ℂ ((R.homLine L).cohomology 1) := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod, d])
  have hd : IsDefiningSection s (range Y.map) := by
    rw [Y.isNormalization.range_eq]
    exact hr.isDefiningSection d hs
  have he := Y.isNormalization.closedEmbedding_of_smooth hs
  have hi := fun y ↦ Y.isNormalization.immersion y (hs.slice _ (Y.isNormalization.mem y))
  have h := finrank_divisorModule_zero_le hr.dense_nonzero L
  rw [(hd.divisorCohomologyEquiv L Y.holomorphic he hi 0).finrank_eq,
    (cohomologyZero _).finrank_eq] at h
  exact h

omit [ConnectedSpace X] [CompactSpace X] [T2Space X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem exists_section_of_homLine_of_dense (hd : Dense {x | s.val x ≠ 0})
    (h : 0 < finrank ℂ (R.homLine J).sections) : ∃ v : J.sections, v ≠ 0 := by
  have ht : Nontrivial (R.homLine J).sections := nontrivial_of_finrank_pos h
  obtain ⟨a, ha⟩ := exists_ne (0 : (R.homLine J).sections)
  refine ⟨Hom.mapSections a s, fun hz ↦ ha ?_⟩
  refine eq_hom_of_mapSections_eq hd (hz.trans ?_)
  apply Subtype.ext
  funext x
  exact (zero_mul _).symm

end ComplexGeometry.LineCocycle
