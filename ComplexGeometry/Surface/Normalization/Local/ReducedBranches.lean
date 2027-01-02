module

import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
import ComplexGeometry.Surface.Normalization.Branch.BranchWeight
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Normalization.Branch.BranchSum
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.ReduceModChar

/-!
# The orders of the branches of a reduced curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι : Type u}
  {L : LineCocycle E X ι} {s : L.sections}

namespace CurveResolution

variable (R : CurveResolution s)

variable {Z : Set X} (hr : L.IsReducedSection s Z)

include hr in
theorem weight_eq_one (b : R.Curve) : R.weight b = 1 := by
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod,R.dimension])
  exact R.weight_eq_one_of_smooth (fun _ hz ↦ (hr.multiplicityAt_eq_one_iff_smooth e hz).mpr) b

include hr R in
theorem isDefiningSection_strict :
    IsDefiningSection R.strict (range R.inclusion) := by
  refine ⟨fun y ↦ by rw [R.range_inclusion]; exact Iff.rfl,?_⟩
  intro y hy
  let b : R.Curve := ⟨y,hy⟩
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod,R.dimension])
  apply (multiplicityAt_eq_one_iff e hy).mp
  exact (R.weight_eq b).symm.trans (by rw [R.weight_eq_one hr,Nat.cast_one])

include hr in
theorem localIntersection_eq_sum_branchOrder [CompactSpace X]
    {κ : Type*} {K : LineCocycle E X κ} {t : K.sections} (hf : (commonZeros s t).Finite) (x : X) :
    localIntersection s t x =
      ∑ b ∈ (R.isCurveNormalization.finite x).toFinset,
        (R.isCurveNormalization.branchOrder t b).toNat := by
  rw [R.localIntersection_eq_sum hf]
  simp only [R.weight_eq_one hr,one_mul]

end CurveResolution

namespace LineCocycle.IsReducedSection

/-- Obtain a single normalization that computes all proper intersections
of a given reduced compact curve by orders along its branches. -/
theorem exists_normalization [CompactSpace X] {Z : Set X}
    (hr : L.IsReducedSection s Z) (d : finrank ℂ E = 2) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B)
      (_ : IsManifold 𝓘(ℂ) ∞ B) (_ : T2Space B) (_ : CompactSpace B)
      (i : B → X) (h : IsCurveNormalization E Z i),
      ∀ {κ : Type*} {K : LineCocycle E X κ} {t : K.sections}, (commonZeros s t).Finite →
        ∀ x, localIntersection s t x =
          ∑ b ∈ (h.finite x).toFinset, (h.branchOrder t b).toNat := by
  have he : {y | s.val y = 0} = Z := Set.ext (fun y ↦ hr.eq_zero_iff y)
  subst Z
  obtain ⟨R⟩ := nonempty_curveResolution d hr.dense_nonzero
  exact ⟨R.Curve,R.curveTopology,R.curveCharts,R.curveManifold,R.curveHausdorff,
    R.curveCompact,R.normalization,R.isCurveNormalization,
    fun hf x ↦ R.localIntersection_eq_sum_branchOrder hr hf x⟩

end LineCocycle.IsReducedSection

end ComplexGeometry
