module

import ComplexGeometry.Sheaf.DirectImage.Determinant.FirstDeterminant
import ComplexGeometry.LineBundle.Determinant.DeterminantDegree
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.LineBundle.Determinant.DeterminantLine
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# A lower bound on the degree from one fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

variable [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

variable {I : Type} [Fintype I] [DecidableEq I] {ι : Type*}
  (C : HolomorphicModule.TupleCover (holomorphicFirstDirectImage hp) I ι)
  (v : I → moduleCohomology (holomorphicFirstDirectImage hp) 0)

theorem degree_detLine_nonneg_of_fiberValue
    (hv : LinearIndependent ℂ (fun j ↦
      holomorphicFirstValue hp hi (b := b) (fun z ↦ z.property) (v j))) :
    0 ≤ C.detLine.degree := by
  have hw : C.wedgeClasses v ≠ 0 :=
    (C.wedgeClasses_ne_zero_iff v).mpr ⟨b, wedgeClasses_ne_zero_of_fiberValue hp b hi C v hv⟩
  exact C.degree_detLine_nonneg hw

theorem isFreeTuple_of_fiberValue_of_degree_nonpos
    (hv : LinearIndependent ℂ (fun j ↦
      holomorphicFirstValue hp hi (b := b) (fun z ↦ z.property) (v j))) (hd : C.detLine.degree ≤ 0) :
    HolomorphicModule.IsFreeTuple (fun j ↦ moduleCohomologyZero _ (v j)) := by
  have hw : C.wedgeClasses v ≠ 0 :=
    (C.wedgeClasses_ne_zero_iff v).mpr ⟨b, wedgeClasses_ne_zero_of_fiberValue hp b hi C v hv⟩
  have hzero : C.detLine.degree = 0 := le_antisymm hd (C.degree_detLine_nonneg hw)
  exact C.isFreeTuple_of_degree_zero hzero hw

end ComplexGeometry
