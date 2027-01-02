module

public import ComplexGeometry.Surface.Intersection.Twisted.Index
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import ComplexGeometry.Surface.Intersection.Twisted.TangentCore
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Manifold.Topology.ComplexEulerNumber

/-!
# Zeros of the field and the sign of its Euler number
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open Bundle CategoryTheory TopologicalSpace
open scoped TauCeti.ComplexManifold ENat

variable {F X ι : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [TopologicalSpace X] [T2Space X] [ChartedSpace F X]
  [IsManifold 𝓘(ℂ,F) ∞ X] {r : ℕ} (d : finrank ℂ F = r+1) (L : LineCocycle F X ι)

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

open Singular

variable [CompactSpace X]

theorem field_euler_sign (V : ∀ y : X, TangentSpace 𝓘(ℂ,F) y)
    (hv : HolomorphicField L V) (hfin : {y | V y = 0}.Finite) :
    let k := ((complexFundamentalOrientation X d).evalFundamentalClass
      (real_dimension_of_complex d) integerCoefficients.{0} (ContinuousMap.id X)
      (complexEulerClass F (vectorCore L).Fiber d)).down
    0 ≤ k ∧ (k = 0 ↔ ∀ x, V x ≠ 0) := by
  let := VectorBundle.restrictScalars ℝ ℂ F (vectorCore L).Fiber
  let s (x : X) : (vectorCore L).Fiber x := V x
  have hs : Continuous fun y ↦ TotalSpace.mk' F y (s y) := continuous_field L V hv
  have hZ : {x | s x = 0}.Finite := hfin
  dsimp only
  rw [complexEulerClass_def, VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex _ _
    (complexFundamentalOrientation X d) hs _ hZ]
  by_cases h : ∀ x, V x ≠ 0
  · have he : hZ.toFinset = ∅ := by
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
      exact h x
    simp [he,h]
  · obtain ⟨x,hx⟩ := not_forall.mp h
    have hp := Finset.sum_pos (s := hZ.toFinset)
      (fun x hx ↦ sectionIndex_pos d L V hv hfin (hZ.mem_toFinset.mp hx))
      (show hZ.toFinset.Nonempty from ⟨x,hZ.mem_toFinset.mpr (not_ne_iff.mp hx)⟩)
    exact ⟨hp.le,iff_of_false hp.ne' h⟩

end ComplexGeometry.SurfaceIndex
