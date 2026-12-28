module

public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfacePeriod
public import ComplexGeometry.AnalyticSet.Basic

/-!
# Slices and the chart criterion for a submanifold complement

The period extension criterion places the normal coordinate first.
The two conventions agree after exchanging coordinates and shrinking
the chart to the neighbourhood where the local equation holds.
-/

@[expose] public noncomputable section

open Function Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TopologicalSpace

variable {F D E M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] {U : Opens M}

private def swapSlice (c : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F × D) M (F × D) ∞) :
    PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,D × F) M (D × F) ∞ := by
  let a := ContinuousLinearEquiv.prodComm ℂ F D
  let p : PartialDiffeomorph 𝓘(ℂ,F × D) 𝓘(ℂ,D × F) (F × D) (D × F) ∞ :=
    { toPartialEquiv := a.toEquiv.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := a.contDiff.contMDiff.contMDiffOn
      contMDiffOn_invFun := a.symm.contDiff.contMDiff.contMDiffOn }
  exact c.trans p

theorem isComplexSubmanifoldComplement_iff_slices :
    IsComplexSubmanifoldComplement 𝓘(ℂ,E) D F U ↔
      ∀ x ∉ U, IsHolomorphicSliceAt F D E (U : Set M)ᶜ x := by
  constructor
  · intro h x hx
    obtain ⟨c,hc,he⟩ := h x hx
    refine ⟨swapSlice c,⟨hc,trivial⟩,?_⟩
    filter_upwards [c.open_source.mem_nhds hc] with y hy
    change y ∉ U ↔ (c y).1 = 0
    rw [he y hy,not_ne_iff]
  intro h x hx
  obtain ⟨c,hc,he⟩ := h x hx
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp he
  let d := swapSlice c
  let w := d.toOpenPartialHomeomorph.restrOpen V hVo
  let r : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,D × F) M (D × F) ∞ :=
    { toPartialEquiv := w.toPartialEquiv
      open_source := w.open_source
      open_target := w.open_target
      contMDiffOn_toFun := d.contMDiffOn_toFun.mono fun _ h ↦ h.1
      contMDiffOn_invFun := d.contMDiffOn_invFun.mono fun _ h ↦ h.1 }
  refine ⟨r,⟨⟨hc,trivial⟩,hxV⟩,fun y hy ↦ ?_⟩
  change y ∈ U ↔ (c y).2 ≠ 0
  apply not_iff_not.mp
  rw [not_ne_iff]
  exact hV hy.2

theorem isSmoothHypersurfaceComplement_iff :
    IsSmoothHypersurfaceComplement 𝓘(ℂ,E) F U ↔
      IsSmoothHypersurface F E (U : Set M)ᶜ :=
  isComplexSubmanifoldComplement_iff_slices.trans
    ⟨fun h ↦ ⟨U.isOpen.isClosed_compl,h⟩,fun h ↦ h.slice⟩

theorem IsSmoothHypersurface.complement {S : Set M} (h : IsSmoothHypersurface F E S) :
    IsSmoothHypersurfaceComplement 𝓘(ℂ,E) F (⟨Sᶜ,h.closed.isOpen_compl⟩ : Opens M) := by
  rw [isSmoothHypersurfaceComplement_iff]
  simpa only [Opens.coe_mk,compl_compl] using h

theorem IsSmoothHypersurface.isAnalyticSubset {S : Set M} (h : IsSmoothHypersurface F E S) :
    IsAnalyticSubset E S := by
  intro x
  obtain ⟨V,f,hx,hf⟩ := h.exists_regular_equation x
  let s : HolomorphicFunction E V := ⟨f ∘ Subtype.val,fun y ↦
    contMDiffAt_subtype_iff.mpr (hf y y.property).regular⟩
  refine ⟨V,hx,1,fun _ ↦ s,fun y ↦ ?_⟩
  exact ⟨fun hy _ ↦ (hf y y.property).zero_iff.mpr hy,
    fun hy ↦ (hf y y.property).zero_iff.mp (hy 0)⟩

end ComplexGeometry
