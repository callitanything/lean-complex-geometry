module

import ComplexGeometry.Surface.Intersection.Local.IntersectionPullback
import ComplexGeometry.Sheaf.Cohomology.Compact.CompactSupportCohomology
import ComplexGeometry.Manifold.Open.OpenInclusion
import ComplexGeometry.Manifold.Chart.ChartCovers
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Surface.Intersection.Local.IntersectionStalk

/-!
# Finite length at any isolated common zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {x : M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- The local algebra is finite-dimensional even when the ambient manifold and
the two zero sets are noncompact. -/
theorem IsolatedCommonZeroAt.finiteDimensional (hi : IsolatedCommonZeroAt s t x) :
    FiniteDimensional ℂ (IntersectionAlgebra s t x) := by
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hi
  let e := chartAt E x
  let D : Opens M := ⟨V ∩ e.source,ho.inter e.open_source⟩
  obtain ⟨U,i,hu,hs⟩ := exists_secondCountable_open E
    (show x ∈ D from ⟨hx,mem_chart_source E x⟩)
  let j : U → e.source := fun y ↦ ⟨y.val,(i y.property).2⟩
  have hj : Topology.IsOpenEmbedding j :=
    (e.open_source.isOpenEmbedding_subtypeVal.of_comp_iff j).mp U.isOpen.isOpenEmbedding_subtypeVal
  have : T2Space e.source := e.toHomeomorphSourceTarget.symm.t2Space
  have : T2Space U := hj.isEmbedding.t2Space
  let b : U := ⟨x,hu⟩
  have hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (Subtype.val : U → M) := contMDiff_subtypeVal
  let a := L.pullbackSections hp s
  let c := K.pullbackSections hp t
  have hf : (commonZeros a c).Finite := by
    apply (Set.finite_singleton b).subset
    intro y hy
    exact Subtype.ext (hV (i y.property).1 hy.1 hy.2)
  let A := trivial E U
  have hc := isCoherent_intersectionModule a c A
  have := hc.finiteDimensional_moduleStalk_of_finite hf
    (fun y hy ↦ subsingleton_intersectionStalk a c A y hy) b
  let u := intersectionAlgebraEquiv s t hp (isLocalDiffeomorph_openVal 𝓘(ℂ,E) U b)
  exact Module.Finite.of_surjective _
    ((intersectionStalkEquiv a c A b).trans u.symm.toLinearEquiv).surjective

theorem IsolatedCommonZeroAt.pos_iff (hi : IsolatedCommonZeroAt s t x) :
    0 < localIntersection s t x ↔ s.val x = 0 ∧ t.val x = 0 := by
  have := hi.finiteDimensional
  exact localIntersection_pos_iff s t x

end LineCocycle

end ComplexGeometry
