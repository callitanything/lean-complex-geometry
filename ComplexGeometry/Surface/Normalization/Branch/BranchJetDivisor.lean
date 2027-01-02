module

import ComplexGeometry.Curve.Branch.BranchConductor
import ComplexGeometry.Surface.Divisor.Cohomology.CompactCurveCohomology
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Germ.CurveGermParameter
public import ComplexGeometry.Curve.Normalization.LocalDefect
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Surface.Normalization.TotalDelta

/-!
# A jet bound for normalization defects on a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (ha : IsAnalyticHypersurface E S)

namespace IsCurveNormalization

/-- A sufficient divisor for interpolation. The bound on each branch
is uniform over the branches at the same point and need not be minimal. -/
def branchJetDivisor : Function.locallyFinsupp B ℤ where
  toFun b := ((h.delta (i b) + h.delta (i b) * h.delta (i b) : ℕ) : ℤ)
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := by
    intro b _
    refine ⟨univ,univ_mem,?_⟩
    apply (h.preimage_finite (h.finite_singular_of_compact_source d ha)).subset
    rintro y ⟨_,hy⟩
    apply (h.delta_pos_iff d ha _).mp
    apply Nat.pos_of_ne_zero
    intro hz
    exact hy (by simp [hz])

theorem branchJetDivisor_nonneg : 0 ≤ h.branchJetDivisor d ha :=
  fun _ ↦ Int.natCast_nonneg _

theorem branchJetDivisor_toNat (b : B) :
    (h.branchJetDivisor d ha b).toNat = h.delta (i b) + h.delta (i b) * h.delta (i b) :=
  Int.toNat_natCast _

theorem mem_range_fiberPullback_of_jet (x : X)
    (v : ∀ a : ↥(i ⁻¹' {x}), holomorphicGerms ℂ a.val)
    (hv : ∀ a, parameter a.val ^ (h.branchJetDivisor d ha a.val).toNat ∣ v a) :
    v ∈ Set.range (fiberPullback h.holomorphic x) := by
  let := (h.finite x).to_subtype
  have := h.finiteDimensional_defect d ha x
  apply mem_range_of_parameter_pow_dvd (fun a : ↥(i ⁻¹' {x}) ↦ a.val)
    (fiberPullback h.holomorphic x) (h.delta x + h.delta x * h.delta x) le_rfl v
  intro a
  have he : i a.val = x := a.property
  simpa only [branchJetDivisor_toNat,he] using hv a

end IsCurveNormalization

end ComplexGeometry
