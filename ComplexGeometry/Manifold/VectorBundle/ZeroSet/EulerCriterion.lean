module

public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import ComplexGeometry.Manifold.VectorBundle.ZeroSet.Elimination
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing

/-!
# Finite zero sets and smooth nonvanishing sections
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

omit [ConnectedSpace M] [∀ (y : M), IsTopologicalAddGroup (E y)] [∀ (y : M), ContinuousSMul ℝ (E y)] in
/-- Changing only the base charts suffices to produce a continuous
section whose zero set is finite. -/
theorem exists_finite [IsManifold 𝓘(ℝ,V) ∞ M] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ,V)]
    (heq : Module.finrank ℝ V = Module.finrank ℝ F) :
    ∃ s : ∀ y, E y, (Continuous fun x ↦ TotalSpace.mk' F x (s x)) ∧ {x | s x = 0}.Finite := by
  let W' := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let t : V ≃L[ℝ] W' := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let Φ := t.toDiffeomorph
  let := Φ.toHomeomorph.chartedSpaceComp M
  let := Φ.isManifold_chartedSpaceComp M
  let : ContMDiffVectorBundle ∞ F E 𝓘(ℝ,W') :=
    ⟨fun e e' he he' ↦ (Φ.contMDiffOn_chartedSpaceComp_left_iff).mpr
      (ContMDiffVectorBundle.contMDiffOn_coordChangeL e e')⟩
  obtain ⟨s,_,hz⟩ := exists_contMDiffSection_regular_finite_zero_of_finrank_eq
    (n := ∞) (X := W') (F := F) (V := E) (finrank_euclideanSpace_fin.trans heq)
  exact ⟨s,s.contMDiff.continuous,hz⟩

include hEuler in
theorem smooth_zero_free
    [IsManifold 𝓘(ℝ,V) ∞ M] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ,V)] :
    ∃ t : ContMDiffSection 𝓘(ℝ, V) F ∞ E, ∀ x, t x ≠ 0 := by
  obtain ⟨s,hs,hz⟩ := exists_finite (E := E) (hV.trans hF.symm)
  obtain ⟨r,hr,hne⟩ := eliminate_zeros hV hF o oM hEuler hs hz
  exact exists_contMDiffSection_forall_ne_zero_of_continuous
    (I := 𝓘(ℝ, V)) (n := ⊤) hr hne

end ComplexGeometry.SurfaceAnalysis
