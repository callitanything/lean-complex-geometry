module

public import ComplexGeometry.Surface.Resolution.ResolutionCurve
import ComplexGeometry.Divisor.Reduced.SmoothSupportLength
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.Surface.Blowup.Transform.StrictCycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Local intersection length as a weighted sum over branches
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
namespace IsCurveNormalization

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

variable (h : IsCurveNormalization E S i)
    {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    {s : L.sections} {t : K.sections}

/-- Order of the second local equation along one branch. -/
def branchOrder (t : K.sections) (b : B) : ℕ∞ :=
  (K.pullback h.holomorphic).vanishingOrder (K.pullbackSections h.holomorphic t) b

theorem branchOrder_ne_top [T1Space B] (hs : {y | s.val y = 0} = S)
    (ht : IsolatedCommonZeroAt s t (i b)) : h.branchOrder t b ≠ ⊤ :=
  h.vanishingOrder_ne_top hs ht

theorem branchOrder_eq_zero_iff [IsManifold 𝓘(ℂ) ∞ B] :
    h.branchOrder t b = 0 ↔ t.val (i b) ≠ 0 :=
  ((K.pullback h.holomorphic).vanishingOrder_eq_zero _)

end IsCurveNormalization

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι : Type u}
  {L : LineCocycle E X ι} {s : L.sections}

namespace CurveResolution

variable (R : CurveResolution s)

variable {κ : Type*} {K : LineCocycle E X κ} {t : K.sections}

theorem localIntersection_inclusion (b : R.Curve)
    (ht : IsolatedCommonZeroAt R.strict (K.pullbackSections R.holomorphic t) (R.inclusion b)) :
    localIntersection R.strict (K.pullbackSections R.holomorphic t) (R.inclusion b) =
      R.weight b * (R.isCurveNormalization.branchOrder t b).toNat := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,R.dimension])
  exact localIntersection_intrinsic e R.smooth b
    (multiplicityAt_ne_top_of_dense R.strict_dense _) ht

theorem sum_on_fiber {A : Type*} [AddCommMonoid A] {f : R.Space → A}
    (hf : Function.support f ⊆ {y | R.strict.val y = 0}) (x : X) :
    ∑ᶠ y ∈ R.projection ⁻¹' {x}, f y =
      ∑ᶠ b ∈ R.normalization ⁻¹' {x}, f (R.inclusion b) := by
  have hh : R.inclusion '' (R.normalization ⁻¹' {x}) =
      R.projection ⁻¹' {x} ∩ {y | R.strict.val y = 0} := by
    rw [normalization,preimage_comp,image_preimage_eq_inter_range,R.range_inclusion]
  rw [← finsum_mem_image R.closedEmbedding_inclusion.injective.injOn,hh]
  conv_lhs => rw [← finsum_mem_inter_support]
  conv_rhs => rw [← finsum_mem_inter_support]
  rw [inter_assoc,inter_eq_self_of_subset_right hf]

/-- A separate contribution for each branch through the point, with the weight
of the branch in the original divisor. -/
theorem localIntersection_eq_sum [CompactSpace X]
    (hf : (commonZeros s t).Finite) (x : X) :
    localIntersection s t x =
      ∑ b ∈ (R.isCurveNormalization.finite x).toFinset,
        R.weight b * (R.isCurveNormalization.branchOrder t b).toNat := by
  let f : R.Space → ℤ := fun y ↦ localIntersection R.strict (K.pullbackSections R.holomorphic t) y
  have hs : Function.support f ⊆ {y | R.strict.val y = 0} := by
    intro y hy
    by_contra hn
    exact hy (by simp [f,localIntersection_eq_zero _ _ _ (fun h ↦ hn h.1)])
  rw [← Nat.cast_inj (R := ℤ),R.sequence.localIntersection_eq_sum R.dense hf,R.sum_on_fiber hs,
    finsum_mem_eq_finite_toFinset_sum _ (R.isCurveNormalization.finite x),Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact congrArg Nat.cast (R.localIntersection_inclusion b
    (isolatedCommonZeroAt_of_finite _ (R.sequence.finite_commonZeros hf)))

end CurveResolution

end ComplexGeometry
