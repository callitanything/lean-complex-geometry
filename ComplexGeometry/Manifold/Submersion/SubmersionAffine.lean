module

import ComplexGeometry.Manifold.UpperHalfPlane.RealAffineParameters
public import ComplexGeometry.Manifold.Submersion.SubmersionChart
import ComplexGeometry.Fibration.Section.Chart.FiberTransitions
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Real affine transitions on a submersion
-/

public section

open Function Filter Set
open scoped ContDiff Topology Manifold

namespace ComplexGeometry

variable {E F D M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  {π : M → B} {b : B} {x : M}

namespace SubmersionChart

variable (C : SubmersionChart F E D π b)

/-- The vertical neighborhood filter under the inverse chart. -/
theorem map_vertical (hx : x ∈ C.source) :
    map (fun z ↦ C.coord.invFun (z,(C.coord x).2)) (𝓝 (C.coord x).1) = 𝓝[π ⁻¹' {π x}] x := by
  let e := C.coord.toOpenPartialHomeomorph
  let f : F → F × D := fun z ↦ (z,(C.coord x).2)
  let g : M → F := fun y ↦ (C.coord y).1
  have he := C.subset hx
  have hi : e.symm (C.coord x) = x := e.left_inv he
  have ht : C.coord x ∈ e.target := e.map_source he
  have h₁ : Tendsto f (𝓝 (C.coord x).1) (𝓝 (C.coord x)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have h₂ : Tendsto (e.symm ∘ f) (𝓝 (C.coord x).1) (𝓝 x) :=
    by simpa only [hi] using (e.continuousAt_symm ht).tendsto.comp h₁
  change map (e.symm ∘ f) _ = _
  apply le_antisymm
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h₂,?_⟩
    filter_upwards [h₁.eventually (e.open_target.eventually_mem ht),
      h₂.eventually (C.open_source.eventually_mem hx)] with y hy hy'
    apply (chartAt D b).injOn (C.map_source hy') (C.map_source hx)
    rw [← C.proj _ hy',← C.proj _ hx]
    have hr := congrArg Prod.snd (e.right_inv hy)
    exact hr
  have h₃ : Tendsto g (𝓝[π ⁻¹' {π x}] x) (𝓝 (C.coord x).1) :=
    (e.continuousAt he).fst.continuousWithinAt
  have h₄ : Tendsto (e.symm ∘ f ∘ g) (𝓝[π ⁻¹' {π x}] x) (map (e.symm ∘ f) (𝓝 (C.coord x).1)) :=
    (tendsto_map.comp h₃)
  suffices h : Tendsto id (𝓝[π ⁻¹' {π x}] x) (map (e.symm ∘ f) (𝓝 (C.coord x).1)) by
    simpa [Tendsto] using h
  apply h₄.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (C.open_source.mem_nhds hx)]
    with y hy hy'
  have hf : f (g y) = C.coord y := Prod.ext rfl
    (by change (C.coord x).2 = _; rw [C.proj _ hx,C.proj _ hy',show π y = π x from hy])
  exact (congrArg (⇑e.symm) hf).trans (e.left_inv (C.subset hy'))

end SubmersionChart

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,D) ∞ B]

theorem RealUpperAffine.transition_of_submersion (e : E ≃ₗ[ℂ] F × D)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ π) (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) π x))
    {f g : M → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hn : ¬ ∀ᶠ y in 𝓝[π ⁻¹' {π x}] x, g y = g x)
    (he : ∀ᶠ y in 𝓝 x, ∃ a : RealUpperAffine, ∀ᶠ z in 𝓝[π ⁻¹' {π y}] y, f z = a.act (g z)) :
    ∃ a : RealUpperAffine, ∀ᶠ y in 𝓝 x, f y = a.act (g y) := by
  obtain ⟨C,hx⟩ := exists_submersionChart e hp hd rfl
  let d := C.coord.toOpenPartialHomeomorph
  have hm := C.subset hx
  have ht := d.map_source hm
  have hi : C.coord.invFun (C.coord x) = x := d.left_inv hm
  have hc := C.coord.contMDiffOn_invFun.contMDiffAt (C.coord.open_target.mem_nhds ht)
  have af : AnalyticAt ℂ (f ∘ C.coord.invFun) (C.coord x) :=
    LineCocycle.FiberPatch.analyticAt_model ((show ContMDiffAt _ _ _ f (C.coord.invFun (C.coord x))
      from hi.symm ▸ hf).comp _ hc)
  have ag : AnalyticAt ℂ (g ∘ C.coord.invFun) (C.coord x) :=
    LineCocycle.FiberPatch.analyticAt_model ((show ContMDiffAt _ _ _ g (C.coord.invFun (C.coord x))
      from hi.symm ▸ hg).comp _ hc)
  rw [← C.map_vertical hx,eventually_map] at hn
  have hh : ∀ᶠ z in 𝓝 (C.coord x), z ∈ d.target ∧ d.symm z ∈ C.source ∧
      ∃ a : RealUpperAffine, ∀ᶠ w in 𝓝[π ⁻¹' {π (d.symm z)}] d.symm z, f w = a.act (g w) := by
    have h : Tendsto (⇑d.symm) (𝓝 (C.coord x)) (𝓝 x) := by
      have h := (d.continuousAt_symm ht).tendsto
      rw [d.left_inv hm] at h
      exact h
    exact (d.open_target.eventually_mem ht).and (h.eventually ((C.open_source.eventually_mem hx).and he))
  have hn' : ¬ ∀ᶠ y in 𝓝 (C.coord x).1,
      (g ∘ C.coord.invFun) (y,(C.coord x).2) = (g ∘ C.coord.invFun) ((C.coord x).1,(C.coord x).2) :=
    by simpa only [comp_apply,Prod.mk.eta,hi] using hn
  have hs : ContinuousAt (fun s ↦ ((C.coord x).1,s)) (C.coord x).2 :=
    continuousAt_const.prodMk continuousAt_id
  have hT : ∀ᶠ s in 𝓝 (C.coord x).2, ∃ a : RealUpperAffine, ∀ᶠ y in 𝓝 (C.coord x).1,
      f (C.coord.invFun (y,s)) = a.act (g (C.coord.invFun (y,s))) := by
    filter_upwards [hs.eventually hh] with s h
    obtain ⟨ht',hm',a,ha⟩ := h
    have hr : C.coord (d.symm ((C.coord x).1,s)) = ((C.coord x).1,s) := d.right_inv ht'
    rw [← C.map_vertical hm',eventually_map,hr] at ha
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := transition_of_slices af ag hn' hT
  refine ⟨a,?_⟩
  filter_upwards [C.open_source.eventually_mem hx,(d.continuousAt hm).eventually ha] with y hy hy'
  simpa only [comp_apply,show C.coord.invFun (d y) = y from d.left_inv (C.subset hy)] using hy'

end ComplexGeometry
