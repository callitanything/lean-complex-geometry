module

import ComplexGeometry.Surface.Normalization.Local.LocalBranchLength
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Sum of local intersection lengths on the normalization of a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] (d : finrank ℂ E = 2)
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : B → X}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S p) (hr : L.IsReducedSection s S)

include h hr d in
/-- The finite set may contain additional points. Compactness is required
only on the smooth curve. -/
theorem degree_eq_sum_localIntersection (hf : T.Finite) (ht : commonZeros s a ⊆ T) :
    K.degreeOnCurve h.holomorphic = ∑ x ∈ hf.toFinset, (localIntersection s a x : ℤ) := by
  classical
  let t := K.pullbackSections h.holomorphic a
  have hn : t ≠ 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty B)
    have ho := isolatedCommonZeroAt_of_finite (p y) (hf.subset ht)
    have hh := (h.isolatedCommonZeroAt_iff (Set.ext hr.eq_zero_iff)).mp ho y rfl
    change (K.pullback h.holomorphic).vanishingOrder t y ≠ ⊤ at hh
    intro he
    exact hh (((K.pullback h.holomorphic).vanishingOrder_eq_top t).mpr (by
      filter_upwards [] with z
      exact congrFun (congrArg Subtype.val he) z))
  let W := (h.preimage_finite hf).toFinset
  let D := (K.pullback h.holomorphic).zeroDivisor t hn
  have hd : Function.support D ⊆ (W : Set B) := by
    rw [show Function.support D = _ from (K.pullback h.holomorphic).support_zeroDivisor hn]
    intro y hy
    exact (Set.Finite.mem_toFinset _).mpr (ht ⟨(hr.eq_zero_iff _).mpr (h.mem y),hy⟩)
  have hw : ∀ y ∈ W, p y ∈ hf.toFinset :=
    fun y hy ↦ (hf.mem_toFinset).mpr ((h.preimage_finite hf).mem_toFinset.mp hy)
  rw [degreeOnCurve,← degree_zeroDivisor hn]
  change ∑ᶠ y, D y = _
  rw [finsum_eq_sum_of_support_subset _ hd,← Finset.sum_fiberwise_of_maps_to hw]
  apply Finset.sum_congr rfl
  intro x hx
  have he : {y ∈ W | p y = x} = (h.finite x).toFinset := by
    ext y
    simp only [W,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_preimage,mem_singleton_iff]
    exact and_iff_right_of_imp fun e ↦ e.symm ▸ (Set.Finite.mem_toFinset _).mp hx
  rw [he,h.localIntersection_eq_sum_branchOrder_of_isolated d hr
    (isolatedCommonZeroAt_of_finite x (hf.subset ht)),Nat.cast_sum]
  rfl

end IsCurveNormalization

end ComplexGeometry
