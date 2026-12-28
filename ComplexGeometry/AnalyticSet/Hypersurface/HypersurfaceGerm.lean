module

public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Representing a hypersurface germ on a Hausdorff neighbourhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}

theorem exists_hypersurface_neighbourhood (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) :
    ∃ U : Opens X, x ∈ U ∧ T2Space U ∧
      IsAnalyticHypersurface E ((Subtype.val : U → X) ⁻¹' S) := by
  let e := chartAt E x
  let := ChartedSpace.locallyConnectedSpace E X
  have h := (eventually_contMDiffAt_scalar hf).and (hs.and
    (show ∀ᶠ y in 𝓝 x, y ∈ e.source from e.open_source.mem_nhds (mem_chart_source E x)))
  obtain ⟨V,hV,ho,hx,hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x _ h
  let U : Opens X := ⟨V,ho⟩
  let j : U → e.source := fun y ↦ ⟨y.val,(hV y.property).2.2⟩
  have hj : Topology.IsOpenEmbedding j :=
    (e.open_source.isOpenEmbedding_subtypeVal.of_comp_iff j).mp U.isOpen.isOpenEmbedding_subtypeVal
  have : T2Space e.source := e.toHomeomorphSourceTarget.symm.t2Space
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f ∘ (Subtype.val : U → X)) :=
    fun y ↦ contMDiffAt_subtype_iff.mpr (hV y.property).1
  let s : (trivial E U).sections := ⟨_,mem_trivial_sections_iff.mpr hp⟩
  have hne : s ≠ 0 := by
    intro hz
    obtain ⟨y,hy,hy'⟩ := (hn.and_eventually (show ∀ᶠ z in 𝓝 x, z ∈ V from ho.mem_nhds hx)).exists
    exact hy (congrFun (congrArg Subtype.val hz) ⟨y,hy'⟩)
  refine ⟨U,hx,hj.isEmbedding.t2Space,fun y ↦ ⟨_,hp y,?_,?_⟩⟩
  · exact mem_closure_iff_frequently.mp (dense_nonzero hne y)
  · exact Eventually.of_forall fun z ↦ (hV z.property).2.1

end ComplexGeometry
