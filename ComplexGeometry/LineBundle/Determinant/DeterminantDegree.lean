module

import ComplexGeometry.LineBundle.Determinant.DeterminantIso
import ComplexGeometry.LineBundle.Determinant.DeterminantFrame
import ComplexGeometry.Curve.Degree.NonpositiveDegree
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.LineBundle.Determinant.DeterminantSection

/-!
# Degree and global frames on a compact connected curve
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule.TupleCover

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  {I : Type} [Fintype I] [DecidableEq I] {ι κ : Type*}
  (C : TupleCover N I ι) (D : TupleCover N I κ)
  {v : I → onOpen N ⊤}

theorem degree_detLine_eq : C.detLine.degree = D.detLine.degree := by
  exact (C.detLineIso D).degree_eq

theorem degree_detLine_nonneg (hv : C.wedgeSection v ≠ 0) : 0 ≤ C.detLine.degree := by
  exact LineCocycle.degree_nonneg_of_section hv

theorem isFreeTuple_of_degree_zero (hd : C.detLine.degree = 0)
    (hv : C.wedgeSection v ≠ 0) : IsFreeTuple v := by
  apply (C.isFreeTuple_iff_wedgeSection v).mpr
  exact LineCocycle.nowhere_zero_of_degree_zero hd hv

theorem degree_detLine_eq_zero (hv : IsFreeTuple v) : C.detLine.degree = 0 := by
  apply LineCocycle.IsTrivial.degree_eq_zero
  exact ⟨C.wedgeSection v, (C.isFreeTuple_iff_wedgeSection v).mp hv⟩

theorem degree_detLine_pos (hv : C.wedgeSection v ≠ 0) (hn : ¬ IsFreeTuple v) :
    0 < C.detLine.degree := by
  have hnonneg := C.degree_detLine_nonneg hv
  have hne : C.detLine.degree ≠ 0 := fun h ↦ hn (C.isFreeTuple_of_degree_zero h hv)
  omega

end HolomorphicModule.TupleCover

end ComplexGeometry
