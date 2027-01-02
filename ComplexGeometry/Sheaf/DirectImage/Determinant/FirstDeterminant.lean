module

public import ComplexGeometry.LineBundle.Determinant.DeterminantClasses
import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothFiberScalar
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
import ComplexGeometry.LineBundle.Determinant.DeterminantGerm

/-!
# Evaluating exterior products of direct image sections on a fiber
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

variable {I : Type} [Fintype I] [DecidableEq I] {ι : Type*}
  (C : HolomorphicModule.TupleCover (holomorphicFirstDirectImage hp) I ι)
  (v : I → moduleCohomology (holomorphicFirstDirectImage hp) 0)

theorem wedgeClasses_ne_zero_of_fiberValue
    (hv : LinearIndependent ℂ (fun j ↦
      holomorphicFirstValue hp hi (b := b) (fun z ↦ z.property) (v j))) :
    (C.wedgeClasses v).val b ≠ 0 := by
  change C.wedgeValue (fun j ↦ moduleCohomologyZero _ (v j)) b ≠ 0
  apply C.wedgeValue_ne_zero_of_germ (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property))
    (fun hx f t ↦ holomorphicFirstGerm_smul hp b hx hi f t) _ (by trivial)
  exact hv

theorem wedgeClasses_ne_zero_iff_fiberValue {i : ι} (hi' : b ∈ C.domain i)
    (hs : LinearIndependent ℂ (fun j ↦
      (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hi' (C.frame i j))) :
    (C.wedgeClasses v).val b ≠ 0 ↔
      LinearIndependent ℂ (fun j ↦
      holomorphicFirstValue hp hi (b := b) (fun z ↦ z.property) (v j)) := by
  change C.wedgeValue (fun j ↦ moduleCohomologyZero _ (v j)) b ≠ 0 ↔ _
  exact C.wedgeValue_ne_zero_iff_germ (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property))
    (fun hx f t ↦ holomorphicFirstGerm_smul hp b hx hi f t) _ (by trivial) hi' hs

end ComplexGeometry
