module

import ComplexGeometry.Surface.Blowup.Transform.ExceptionalAxis
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential
import ComplexGeometry.Surface.Blowup.Canonical.Exceptional
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# The kernel of the differential of the blowdown along the exceptional line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]

open Module

theorem ker_blowdown (b : RiemannSphere) :
    (modelDifferential E E (blowdown e a) (exceptional e a b)).ker =
      (modelDifferential ℂ E (exceptional e a) b).range := by
  let p := exceptional e a b
  let u := modelDifferential ℂ E (exceptional e a) b
  let k := modelDifferential E E (blowdown e a) p
  have hle : u.range ≤ k.ker :=
    LinearMap.range_le_ker_iff.mpr (modelDifferential_comp_of_constant
      (contMDiff_exceptional e a) (contMDiff_blowdown e a) (b := a) (fun _ ↦ rfl) b)
  have hx : p ∈ (coord e a (index b)).source := ⟨mem_centeredChart_source e a,mem_angle b⟩
  have h := isRegularEquationAt_axis e a (index b) hx
  have hd := h.surjective (h.zero_iff.mpr (mem_range_self b))
  have hf := (contMDiffAt_iff_contDiffAt.mpr (contDiff_axis (index b)).contDiffAt).comp
    (blowdown e a p) (contMDiffAt_centeredChart e a (mem_centeredChart_source e a))
  rw [mfderiv_comp p (hf.mdifferentiableAt (by simp))
    ((contMDiff_blowdown e a p).mdifferentiableAt (by simp))] at hd
  have hlt : k.ker < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    change Surjective ((modelDifferential E ℂ (axis (index b) ∘ centeredChart e a)
      (blowdown e a p)).comp k) at hd
    obtain ⟨v,hv⟩ := hd 1
    have hz : k v = 0 := LinearMap.mem_ker.mp (by rw [he]; exact Submodule.mem_top)
    rw [LinearMap.comp_apply,hz,map_zero] at hv
    exact zero_ne_one hv
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank ℂ u.range = 1 := by
    have hi : Injective u := injective_mfderiv_exceptional e a b
    rw [LinearMap.finrank_range_of_inj hi, finrank_self]
  rw [finrank_top,finrank_eq_two e] at h1
  omega

end PointBlowup

end ComplexGeometry
