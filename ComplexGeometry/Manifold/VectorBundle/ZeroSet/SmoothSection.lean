module

import ComplexGeometry.Manifold.VectorBundle.ZeroSet.Elimination
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing

/-!
# Smoothing a nowhere vanishing continuous section
-/

@[expose] public noncomputable section

open Set Bundle Metric Topology TauCeti
open scoped ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis

variable {n : ℕ}
variable {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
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

theorem smooth_nowhere_zero
    [IsManifold 𝓘(ℝ, V) ∞ M] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, V)] :
    ∃ t : ContMDiffSection 𝓘(ℝ, V) F ∞ E, ∀ x, t x ≠ 0 := by
  obtain ⟨s,_,hz⟩ := exists_contMDiffSection_regular_finite_zero_of_finrank_eq
    (n := ∞) (X := V) (F := F) (V := E) (hV.trans hF.symm)
  obtain ⟨r,hr,hne⟩ := eliminate_zeros hV hF o oM hEuler s.contMDiff.continuous hz
  exact exists_contMDiffSection_forall_ne_zero_of_continuous
    (I := 𝓘(ℝ, V)) (n := ⊤) hr hne

end ComplexGeometry.SurfaceAnalysis
