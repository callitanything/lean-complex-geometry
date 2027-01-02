module

import ComplexGeometry.Manifold.VectorBundle.ZeroSet.SmallChart
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.VectorBundle.Orientation.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Perfect

/-!
# An infinite coordinate patch with compatible orientations
-/

@[expose] public noncomputable section
open Set Bundle Metric Topology TauCeti
namespace ComplexGeometry.SurfaceAnalysis

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {M V : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M]
  {E : M → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 170000

omit [T2Space M] [FiniteDimensional ℝ V] in
theorem choose_chart {n : ℕ} (o : VectorBundleOrientation F E (Fin (n+1))) (p : M) :
    let e := trivializationAt F E p
    ∃ (U : TopologicalSpace.Opens M) (ω : Orientation ℝ F (Fin (n+1))),
      (U : Set M) ⊆ e.baseSet ∧ Nonempty (V ≃ₜ U) ∧
      ∀ x ∈ U, ∀ hx : x ∈ e.baseSet, e.mapOrientation _ hx (o x) = ω := by
  let e := trivializationAt F E p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  obtain ⟨U,hU,hj⟩ := small_chart V p
    (Filter.inter_mem (e.open_baseSet.mem_nhds hp) (o.eventually_mapOrientation_eq' p))
  exact ⟨U,_,fun _ h ↦ (hU h).1,hj,fun _ h ↦ (hU h).2⟩

omit [ChartedSpace V M] [T2Space M] [FiniteDimensional ℝ V] in
theorem unit_patch_infinite [Nontrivial V] (U : TopologicalSpace.Opens M) (j : V ≃ₜ U) :
    ((fun v ↦ (j v).val) '' ball (0 : V) 1).Infinite := by
  exact (infinite_of_mem_nhds (0 : V) (ball_mem_nhds (0 : V) zero_lt_one)).image
    (Subtype.val_injective.comp j.injective).injOn

end ComplexGeometry.SurfaceAnalysis
