module

import ComplexGeometry.Topology.FiberBundle.LocalProduct.CompactProduct
import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Contractible product neighborhoods for a map over an open subset
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {U V : Opens B}

/-- Every point has arbitrarily small open contractible product charts
over the base. The chart uses the original map on the whole inverse image. -/
@[expose]
def HasProductBasis (p : C(X, B)) (U : Opens B) : Prop :=
  ∀ ⦃D : Opens B⦄, D ≤ U → ∀ b : D,
    ∃ V : Opens B, V ≤ D ∧ b.val ∈ V ∧ ContractibleSpace ↥V ∧
      Nonempty (FiberProductChart p (V : Set B) ↥(p ⁻¹' {b.val}))

theorem HasProductBasis.mono (h : HasProductBasis p U) (e : V ≤ U) :
    HasProductBasis p V := by
  intro D hD b
  exact h (hD.trans e) b

set_option backward.isDefEq.respectTransparency false in
theorem HasLocalProducts.hasProductBasis (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E B] [T2Space X]
    (h : HasLocalProducts (p.restrictPreimage U))
    (hc : ∀ b : U, CompactSpace ↥(p ⁻¹' {b.val})) : HasProductBasis p U := by
  intro D hD b
  let bU : U := ⟨b.val, hD b.property⟩
  obtain ⟨O, hO, hbO, ⟨t⟩⟩ := h bU
  let R : Set B := (D : Set B) ∩ Subtype.val '' O
  have hR : IsOpen R := D.isOpen.inter (U.isOpen.isOpenMap_subtypeVal _ hO)
  have hbR : b.val ∈ R := ⟨b.property, ⟨bU, hbO, rfl⟩⟩
  let q := chartAt E b.val
  have hq : b.val ∈ q.source := mem_chart_source E b.val
  have hn : q.symm ⁻¹' R ∈ 𝓝 (q b.val) :=
    (q.symm.continuousAt (q.map_source hq)).preimage_mem_nhds (by simpa only [q.left_inv hq] using hR.mem_nhds hbR)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (q.open_target.mem_nhds (q.map_source hq)) hn)
  let W := q.symm '' Metric.ball (q b.val) r
  have hW : IsOpen W := q.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (hball.trans inter_subset_left)
  have hbW : b.val ∈ W := ⟨q b.val, Metric.mem_ball_self hr, q.left_inv hq⟩
  have hWR : W ⊆ R := image_subset_iff.mpr (hball.trans inter_subset_right)
  let V : Opens B := ⟨W, hW⟩
  have hVD : V ≤ D := fun y hy ↦ (hWR hy).1
  have hVU : V ≤ U := hVD.trans hD
  have hVO (y : V) : (⟨y.val, hVU y.property⟩ : U) ∈ O := by
    obtain ⟨z, hz, hzval⟩ := (hWR y.property).2
    have heq : z = ⟨y.val, hVU y.property⟩ := Subtype.ext hzval
    exact heq ▸ hz
  let H : Metric.ball (q b.val) r ≃ₜ V :=
    q.symm.homeomorphOfImageSubsetSource (hball.trans inter_subset_left) rfl
  have hcontract : ContractibleSpace V := H.contractibleSpace_iff.mp
    ((convex_ball (q b.val) r).contractibleSpace ⟨q b.val, Metric.mem_ball_self hr⟩)
  refine ⟨V, hVD, hbW, hcontract, ?_⟩
  let : CompactSpace ↥(p ⁻¹' {b.val}) := hc bU
  let m := tubeFiberHomeomorph p.continuous bU
  let k : V → O := fun y ↦ ⟨⟨y.val, hVU y.property⟩, hVO y⟩
  have hk : Continuous k := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  let a : V → ↥(p ⁻¹' {b.val}) → X := fun y z ↦ (t.slice (k y) (m z)).val.val
  apply nonempty_fiberProductChart_of_bijOn (e := a)
  · have hh : Continuous (fun w : V × ↥(p ⁻¹' {b.val}) ↦ t.slice (k w.1) (m w.2)) :=
      t.e.symm.continuous.comp (hk.comp continuous_fst |>.prodMk (m.continuous.comp continuous_snd))
    exact continuous_subtypeVal.comp (continuous_subtypeVal.comp hh)
  · intro y
    refine ⟨?_, ?_, ?_⟩
    · intro z _
      have hh := t.proj_slice (k y) (m z)
      exact congrArg Subtype.val hh
    · intro z _ z' _ hz
      apply m.injective
      apply (t.bijOn_slice (k y)).2.1 (mem_univ _) (mem_univ _)
      exact Subtype.ext hz
    · intro x hx
      have hp : p x = y.val := hx
      let xU : ↥(p ⁻¹' (U : Set B)) := ⟨x, by change p x ∈ U; rw [hp]; exact hVU y.property⟩
      have hxU : xU ∈ (p.restrictPreimage U) ⁻¹' {(k y).val} := Subtype.ext hp
      obtain ⟨z, _, hz⟩ := (t.bijOn_slice (k y)).2.2 hxU
      refine ⟨m.symm z, trivial, ?_⟩
      change (t.slice (k y) (m (m.symm z))).val.val = x
      simpa only [Homeomorph.apply_symm_apply] using congrArg Subtype.val hz

end ComplexGeometry
