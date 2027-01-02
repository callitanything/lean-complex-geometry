module

import ComplexGeometry.Manifold.Function.LocalSquareMaximum
public import ComplexGeometry.Manifold.Function.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant primitives from compatible corrected squares
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] {J : Type*} {U : J → Opens X}

/-- The local real potentials glue exactly. The maximum principle first
makes the global potential constant, then each local holomorphic map. -/
theorem locallyConstant_of_square_corrections (hu : iSup U = ⊤)
    (g f : ∀ i, HolomorphicFunction E (U i))
    (he : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      ‖g i ⟨x,hi⟩‖ ^ 2 / 2 - (f i ⟨x,hi⟩).im =
      ‖g j ⟨x,hj⟩‖ ^ 2 / 2 - (f j ⟨x,hj⟩).im) :
    ∀ i, IsLocallyConstant (g i) := by
  have hcov (x : X) : ∃ i, x ∈ U i :=
    Opens.mem_iSup.mp (by rw [hu]; trivial)
  choose j hj using hcov
  let F (i : J) (x : U i) := ‖g i x‖ ^ 2 / 2 - (f i x).im
  let u (x : X) := F (j x) ⟨x,hj x⟩
  have huF (i : J) (v : U i) : u v = F i v := he _ _ v _ _
  have hcu : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro x
    let y : U (j x) := ⟨x,hj x⟩
    have hF : Continuous (F (j x)) :=
      (((g (j x)).contMDiff.continuous.norm.pow 2).div_const _).sub
        (Complex.continuous_im.comp (f (j x)).contMDiff.continuous)
    change Tendsto u (𝓝 y.val) _
    rw [← (U (j x)).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y, tendsto_map'_iff]
    change Tendsto _ _ (𝓝 (u y.val))
    rw [huF (j x) y]
    exact (hF.continuousAt (x := y)).tendsto.congr' (Eventually.of_forall fun v ↦ (huF _ v).symm)
  have hloc (i : J) (x : U i) (hx : ∀ y, u y ≤ u x) :
      ∀ᶠ y in 𝓝 x, g i y = g i x ∧ u y = u x := by
    have hmax (y : U i) : F i y ≤ F i x := by rw [← huF, ← huF]; exact hx y
    filter_upwards [eventually_eq_of_square_im_max (g i).contMDiff (f i).contMDiff x hmax]
      with y hy
    exact ⟨hy.1, by rw [huF i y, huF i x]; unfold F; rw [hy.1,hy.2]⟩
  intro i
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn ⟨x.val,mem_univ _⟩
    hcu.continuousOn
  have ha' (y : X) : u y ≤ u a := ha (mem_univ y)
  have ho : IsOpen {y | u y = u a} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    let v : U (j y) := ⟨y,hj y⟩
    change u y = u a at hy
    rw [← (U (j y)).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq v]
    exact (hloc (j y) v (fun z ↦ (ha' z).trans_eq hy.symm)).mono (fun _ h ↦ h.2.trans hy)
  have hs := (show IsClopen {y | u y = u a} from
    ⟨isClosed_eq hcu continuous_const,ho⟩).eq_univ ⟨a,rfl⟩
  have hx : u x = u a := show x.val ∈ {y | u y = u a} by rw [hs]; trivial
  exact (hloc i x (fun z ↦ (ha' z).trans_eq hx.symm)).mono (fun _ h ↦ h.1)

end ComplexGeometry
