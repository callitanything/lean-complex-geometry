module

import ComplexGeometry.Surface.Normalization.Local.IsolatedBranchOrder
import ComplexGeometry.Surface.Normalization.DeltaInvariant
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.Basic
import ComplexGeometry.Curve.Branch.BranchGermLength
import ComplexGeometry.Manifold.Modification.FiberVanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Local intersection length of a reduced equation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B] (ha : IsAnalyticHypersurface E S)

variable {f g : X → ℂ} (hr : IsReducedEquationAt E S f x)
  (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)

include d ha h in
theorem length_eq_sum_curveOrder (ho : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y = x) :
    FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hr.regular,ofFun hg}) ∧
    finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hr.regular,ofFun hg}) =
      ∑ a ∈ (h.finite x).toFinset, (curveOrderAt (g ∘ i) a).toNat := by
  have hz := (h.isolated_iff_fiberPullback_ne_zero hg).mp (by
    filter_upwards [ho,hr.support] with y hy he hm
    exact hy (he.mp hm))
  have hk : ∀ u, fiberPullback h.holomorphic x u = 0 ↔ ofFun hr.regular ∣ u := by
    have he : IsReducedEquationAt E (range i) f x := h.range_eq.symm ▸ hr
    exact he.fiberPullback_eq_zero_iff h.holomorphic h.proper.isClosedMap
  let := (h.finite x).fintype
  have := h.finiteDimensional_defect d ha x
  obtain ⟨hd,he⟩ := finrank_pair_eq_sum_curveOrder
    (fun c : ↥(i ⁻¹' {x}) ↦ c.val) (fiberPullback h.holomorphic x) _ _ hk hz
  refine ⟨hd,he.trans ?_⟩
  rw [Finset.sum_subtype _ (p := fun a ↦ a ∈ i ⁻¹' {x}) (fun _ ↦ Set.Finite.mem_toFinset _)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,ha'⟩ _
  change i a = x at ha'
  subst x
  exact congrArg ENat.toNat (curveOrder_ofFun (hg.comp a (h.holomorphic a)))

end IsCurveNormalization

end ComplexGeometry
