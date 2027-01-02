module

import ComplexGeometry.Surface.Normalization.Length
public import ComplexGeometry.Surface.Normalization.Branch.BranchSum
import ComplexGeometry.Surface.Normalization.Euler
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.Manifold.Modification.FiberVanishing
import ComplexGeometry.Surface.Normalization.Local.IsolatedBranchOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Branch formula at one isolated intersection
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
variable {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

include h in
theorem isolatedCommonZeroAt_iff [T1Space B] [IsManifold 𝓘(ℂ) ∞ B]
    (hs : {y | s.val y = 0} = S) :
    IsolatedCommonZeroAt s t x ↔ ∀ a, i a = x → h.branchOrder t a ≠ ⊤ := by
  refine ⟨fun ho a e ↦ h.branchOrder_ne_top hs (e.symm ▸ ho),fun hb ↦ ?_⟩
  have hg := K.mem_sections_iff_at_index.mp t.property x
  have he := (h.isolated_iff_fiberPullback_ne_zero hg).mpr (by
    rintro ⟨a,ha⟩ hh
    change i a = x at ha
    subst x
    exact hb a rfl (curveOrderAt_eq_top.mpr
      ((pullbackAt_ofFun_eq_zero_iff h.holomorphic hg (b := a) rfl).mp hh)))
  unfold IsolatedCommonZeroAt
  filter_upwards [he,(K.domain _).isOpen.mem_nhds (K.mem_domain x)] with y hy hd hz ht
  exact hy (hs ▸ show y ∈ {z | s.val z = 0} from hz) ((K.coeff_eq_zero_iff t.val hd).mpr ht)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B]

include d in
theorem localIntersection_eq_sum_branchOrder_of_isolated (hr : L.IsReducedSection s S)
    (ho : IsolatedCommonZeroAt s t x) :
    localIntersection s t x =
      ∑ a ∈ (h.finite x).toFinset, (h.branchOrder t a).toNat := by
  have hf := hr (L.indexAt x) x (L.mem_domain x)
  have hg := K.mem_sections_iff_at_index.mp t.property x
  have he := (h.length_eq_sum_curveOrder d hr.isAnalyticHypersurface hf hg (by
    filter_upwards [ho,(L.domain _).isOpen.mem_nhds (L.mem_domain x),
      (K.domain _).isOpen.mem_nhds (K.mem_domain x)] with y hy ha hb hz ht
    exact hy ((L.coeff_eq_zero_iff s.val ha).mp hz) ((K.coeff_eq_zero_iff t.val hb).mp ht))).2
  refine he.trans (Finset.sum_congr rfl ?_)
  intro a ha
  have e : i a = x := (Set.Finite.mem_toFinset _).mp ha
  subst x
  rfl

end IsCurveNormalization

end ComplexGeometry
