module

import ComplexGeometry.Sheaf.DirectImage.Determinant.FirstDeterminantDegree
import ComplexGeometry.Fibration.Sphere.Edge.EdgeBasis
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Determinant.DeterminantLine
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A cohomology basis from restrictions to one regular fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ)
  (b : RiemannSphere) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable {I : Type} [Fintype I] [DecidableEq I] {ι : Type*}
  (C : HolomorphicModule.TupleCover (holomorphicFirstDirectImage hp) I ι)
  (β : I → holomorphicCohomology E X 1)

variable (hβ : let A := regularFiberAtlas e hp b hd
    letI := A.chartedSpace
    LinearIndependent ℂ (fun j ↦ holomorphicCohomologyPullback A.contMDiff_val 1 (β j)))

include hβ

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem degree_detLine_nonneg_of_edge_sphere : 0 ≤ C.detLine.degree := by
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  have hv : LinearIndependent ℂ (fun j ↦
      holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property)
        (holomorphicFirstEdge hp (β j))) := by
    have he : (fun j ↦ holomorphicFirstValue hp A.contMDiff_val (b := b)
        (fun z ↦ z.property) (holomorphicFirstEdge hp (β j))) =
        (fun j ↦ holomorphicCohomologyPullback A.contMDiff_val 1 (β j)) := by
      funext j
      exact holomorphicFirstValue_edge hp A.contMDiff_val (fun z ↦ z.property) (β j)
    rw [he]
    exact hβ
  exact degree_detLine_nonneg_of_fiberValue hp b A.contMDiff_val C
    (fun j ↦ holomorphicFirstEdge hp (β j)) hv

include hsurj hc in
omit [T2Space X] in
theorem exists_basis_of_degree_nonpos_of_edge_sphere (hdg : C.detLine.degree ≤ 0) :
    ∃ g : Module.Basis I ℂ (holomorphicCohomology E X 1), ∀ i, g i = β i := by
  let A := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  have hv : LinearIndependent ℂ (fun j ↦
      holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property)
        (holomorphicFirstEdge hp (β j))) := by
    have he : (fun j ↦ holomorphicFirstValue hp A.contMDiff_val (b := b)
        (fun z ↦ z.property) (holomorphicFirstEdge hp (β j))) =
        (fun j ↦ holomorphicCohomologyPullback A.contMDiff_val 1 (β j)) := by
      funext j
      exact holomorphicFirstValue_edge hp A.contMDiff_val (fun z ↦ z.property) (β j)
    rw [he]
    exact hβ
  have hf := isFreeTuple_of_fiberValue_of_degree_nonpos hp b A.contMDiff_val C
    (fun j ↦ holomorphicFirstEdge hp (β j)) hv hdg
  exact exists_basis_of_freeTuple_edge_sphere hp hsurj hc hf

end ComplexGeometry
