module

import ComplexGeometry.Manifold.VectorBundle.ZeroSet.OrientationChart
import ComplexGeometry.Manifold.VectorBundle.ZeroSet.ChangeOfModel
import ComplexGeometry.Manifold.VectorBundle.ZeroSet.ChartExtension
import ComplexGeometry.Manifold.VectorBundle.ZeroSet.Directions
import ComplexGeometry.Manifold.VectorBundle.ZeroSet.BallReplacement
import ComplexGeometry.Manifold.VectorBundle.ZeroSet.Localization
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Removing zeros in a single chart
-/

@[expose] public noncomputable section

open Set Bundle Metric Topology TauCeti
open scoped ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis

variable {n : ℕ}
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "W" => EuclideanSpace ℝ (Fin (n+3))
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace V M]
  {E : M → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℝ (E y)]
  (hV : Module.finrank ℝ V = n+3)
  (hF : Module.finrank ℝ F = n+3)
  (o : VectorBundleOrientation F E (Fin (n+3)))
  (oM : HomologicalOrientation M V (n+3))
  (hEuler : (oM.evalFundamentalClass hV (ModuleCat.of ℤ (ULift.{0} ℤ))
       (ContinuousMap.id M) (o.eulerClass hF)).down = 0)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 300000
include hEuler

theorem eliminate_zeros {s : ∀ y, E y}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (hz : {x | s x = 0}.Finite) :
    ∃ t : ∀ y, E y, (Continuous fun x ↦ TotalSpace.mk' F x (t x)) ∧ ∀ x, t x ≠ 0 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let e := trivializationAt F E p
  obtain ⟨U,orient,hU,⟨j'⟩,ho⟩ := choose_chart (V := V) o p
  have hW : Module.finrank ℝ W = n+3 := finrank_euclideanSpace_fin
  let u : W ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (hW.trans hV.symm)
  let j := u.toHomeomorph.trans j'
  let k : F ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (hF.trans hW.symm)
  have hd : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, hV]
    exact_mod_cast (by omega : 1 < n+3)
  obtain ⟨r,hr,hfin,hsub⟩ := localize_zeros hd hs hz (unit_patch_infinite U j)
  have hZ : {x | r x = 0} ⊆ U := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := hsub hx
    exact (j z).property
  obtain ⟨a,ha⟩ :=
    change_model_degree o hF hV hW oM hEuler hr e U hU hfin hZ orient ho j k
  let f := k.toHomeomorph.toContinuousMap.comp ((fiberCoord hr e hU).comp j.toContinuousMap)
  have hf (z) (hz : 1 ≤ ‖z‖) : f z ≠ 0 := by
    intro he
    obtain ⟨w,hw,hwz⟩ := hsub ((fiberCoord_eq_zero_iff hr e hU (j z)).mp (k.map_eq_zero_iff.mp he))
    obtain rfl := j.injective (Subtype.ext hwz)
    exact (not_lt.mpr hz) (mem_ball_zero_iff.mp hw)
  let : Fact (Module.finrank ℝ W = n+2+1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨G,hG⟩ := extend_directions a hf ha (u := boundaryDirection f hf) (fun _ ↦ rfl)
  obtain ⟨g,hg,he⟩ := replace_in_ball f hf G hG
  refine repair_in_chart hr e U hU j (k.symm.toHomeomorph.toContinuousMap.comp g)
    (fun z h ↦ hg z (k.symm.map_eq_zero_iff.mp h)) ?_ hZ
  intro z hz'
  change k.symm (g z) = _
  rw [he z hz']
  exact k.symm_apply_apply _

end ComplexGeometry.SurfaceAnalysis
