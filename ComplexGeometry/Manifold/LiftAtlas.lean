module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffTransitions

/-!
# Lifting the atlas of a manifold along a local homeomorphism

Choose a neighborhood of each point on which the projection is injective,
and follow the projection by the preferred chart downstairs. This makes the
projection a local diffeomorphism without changing the topology of the cover.
-/

public noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {π : M → N}
  (E : Type*) [TopologicalSpace E] [ChartedSpace E N] (hπ : IsLocalHomeomorph π)

/-- Pull back preferred charts and restrict to a single sheet at each point. -/
@[expose, instance_reducible] def liftAtlas : ChartedSpace E M where
  atlas := Set.range fun x ↦ (hπ.localInverseAt x).symm.trans (chartAt E (π x))
  chartAt x := (hπ.localInverseAt x).symm.trans (chartAt E (π x))
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨x, rfl⟩

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [ChartedSpace F N] [IsManifold 𝓘(𝕜, F) ∞ N]

theorem isManifold_liftAtlas :
    letI := liftAtlas F hπ
    IsManifold 𝓘(𝕜, F) ∞ M := by
  let : ChartedSpace F M := liftAtlas F hπ
  refine { compatible := ?_ }
  rintro - - ⟨x, rfl⟩ ⟨y, rfl⟩
  change (((hπ.localInverseAt x).symm.trans (chartAt F (π x))).symm.trans
    ((hπ.localInverseAt y).symm.trans (chartAt F (π y)))) ∈ contDiffGroupoid ∞ 𝓘(𝕜, F)
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
    (chartAt F (π x)).symm.trans_assoc, ← (hπ.localInverseAt x).trans_assoc]
  apply symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
  · apply contMDiffOn_id.congr
    intro z hz
    simpa using (hπ.apply_localInverseAt_of_mem hz.1)
  · apply contMDiffOn_id.congr
    intro z hz
    simpa using (hπ.apply_localInverseAt_of_mem hz.1)

theorem isLocalDiffeomorph_liftAtlas :
    letI := liftAtlas F hπ
    IsLocalDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F) ∞ π := by
  let : ChartedSpace F M := liftAtlas F hπ
  let : IsManifold 𝓘(𝕜, F) ∞ M := isManifold_liftAtlas hπ
  intro x
  let cM : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F) M F ∞ :=
    { toPartialEquiv := (chartAt F x).toPartialEquiv
      open_source := (chartAt F x).open_source
      open_target := (chartAt F x).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  let cN : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F) N F ∞ :=
    { toPartialEquiv := (chartAt F (π x)).toPartialEquiv
      open_source := (chartAt F (π x)).open_source
      open_target := (chartAt F (π x)).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  let c := cM.trans cN.symm
  have hchart : ⇑(chartAt F x) = chartAt F (π x) ∘ π := by
    change ⇑((hπ.localInverseAt x).symm.trans (chartAt F (π x))) = _
    funext z
    simp
  have hc : x ∈ c.source := by
    change x ∈ (chartAt F x).source ∧ chartAt F x x ∈ (chartAt F (π x)).target
    refine ⟨mem_chart_source F x, ?_⟩
    rw [hchart]
    change chartAt F (π x) (π x) ∈ (chartAt F (π x)).target
    exact (chartAt F (π x)).map_source (mem_chart_source F (π x))
  have heq : EqOn π c c.source := by
    intro z hz
    change π z = (chartAt F (π x)).symm (chartAt F x z)
    rw [hchart]
    change π z = (chartAt F (π x)).symm (chartAt F (π x) (π z))
    apply ((chartAt F (π x)).left_inv ?_).symm
    have hsrc : z ∈ (chartAt F x).source := hz.1
    change z ∈ ((hπ.localInverseAt x).symm.trans (chartAt F (π x))).source at hsrc
    simpa using hsrc.2
  let d : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F) M N ∞ :=
    { toPartialEquiv :=
        { toFun := π
          invFun := c.invFun
          source := c.source
          target := c.target
          map_source' := by
            intro z hz
            rw [heq hz]
            exact c.map_source hz
          map_target' := by
            intro z hz
            exact c.map_target hz
          left_inv' := by
            intro z hz
            rw [heq hz]
            exact c.left_inv hz
          right_inv' := by
            intro z hz
            change π (c.toPartialEquiv.symm z) = z
            rw [heq (c.map_target hz)]
            exact c.right_inv hz }
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := c.contMDiffOn_toFun.congr heq
      contMDiffOn_invFun := c.contMDiffOn_invFun }
  exact d.isLocalDiffeomorphAt _ _ _ hc

theorem chartAt_liftAtlas (x : M) :
    letI := liftAtlas E hπ
    (chartAt E x : M → E) = chartAt E (π x) ∘ π := by
  change ⇑((hπ.localInverseAt x).symm.trans (chartAt E (π x))) = _
  funext y
  simp

end ComplexGeometry
