module

import ComplexGeometry.Surface.LinePair.Frame.Convexity
public import ComplexGeometry.Surface.LinePair.Frame.Determinant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# A complementary vector on a local chart
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle TauCeti ComplexGeometry Module
open scoped ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.Singular
namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] (h : finrank ℂ E = 2) (L : LineCocycle E X ι)
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 320
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle Topology
open Filter Set

local instance realP : VectorBundle ℝ (ℂ × ℂ) (P L) :=
  VectorBundle.restrictScalars ℝ ℂ (ℂ × ℂ) (P L)

local instance diffP : ContMDiffVectorBundle ∞ (ℂ × ℂ) (P L) 𝓘(ℝ,E) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ (ℂ × ℂ) (P L) 𝓘(ℂ,E))

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem local_second (s : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L))
    (x : X) (hs : s x ≠ 0) :
    ∃ U ∈ 𝓝 x, ∃ t : ∀ y, P L y,
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ℂ × ℂ)) ∞
        (fun y ↦ TotalSpace.mk' (ℂ × ℂ) y (t y)) U ∧
        ∀ y ∈ U, det₂ (val₂ L (s y)) (val₂ L (t y)) = 1 := by
  classical
  let e := trivializationAt (ℂ × ℂ) (P L) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let a := fun y ↦ coord₂ L x y (s y)
  have ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞ a e.baseSet :=
    ((e.contMDiffOn_iff (f := fun y ↦ TotalSpace.mk' (ℂ × ℂ) y (s y))
      (fun _ hy ↦ e.mem_source.mpr hy)).mp s.contMDiff.contMDiffOn).2
  have hax : a x ≠ 0 := fun h ↦ hs ((e.linearEquivAt ℝ x hx).map_eq_zero_iff.mp h)
  obtain ⟨w,hw⟩ := second_algebra _ hax
  have hc : Continuous (fun p ↦ det₂ p w) := by unfold det₂; fun_prop
  have hn : ∀ᶠ y in 𝓝 x, det₂ (a y) w ≠ 0 :=
    (hc.continuousAt.comp (ha.continuousOn.continuousAt (e.open_baseSet.mem_nhds hx))).eventually_ne
       (by simp [Function.comp_apply,hw])
  let U := e.baseSet ∩ {y | det₂ (a y) w ≠ 0}
  let g := fun p ↦ (det₂ p w)⁻¹ • w
  let t := fun y ↦ e.symm y (g (a y))
  refine ⟨U,inter_mem (e.open_baseSet.mem_nhds hx) hn,t,?_,?_⟩
  · refine (e.contMDiffOn_iff (s := U) (f := fun y ↦ TotalSpace.mk' (ℂ × ℂ) y (t y))
      (fun y hy ↦ e.mem_source.mpr hy.1)).mpr
      ⟨contMDiffOn_id,?_⟩
    have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞ (g ∘ a) U := by
      intro y hy
      have hden : det₂ (a y) w ≠ 0 := hy.2
      have hg' : ContDiffAt ℝ ∞ g (a y) := by
        have hd : ContDiffAt ℝ ∞ (fun p ↦ det₂ p w) (a y) := by
          unfold det₂
          fun_prop
        exact (hd.inv hden).smul (contDiffAt_const (c := w))
      exact hg'.contMDiffAt.comp_contMDiffWithinAt y ((ha _ hy.1).mono inter_subset_left)
    exact hg.congr fun y hy ↦ congrArg Prod.snd (e.apply_mk_symm hy.1 _)
  · intro y hy
    have hy' : y ∈ L.domain (L.indexAt x) := hy.1.1
    rw [← det_coord L x y hy']
    have he : coord₂ L x y (t y) = g (a y) := congrArg Prod.snd (e.apply_mk_symm hy.1 _)
    rw [he]
    exact det₂_smul_inv hy.2

end ComplexGeometry.SurfaceAnalysis
