module

import ComplexGeometry.LineBundle.Picard.TorsionLocalExtension
import ComplexGeometry.Surface.Normalization.Interpolation
public import ComplexGeometry.Curve.Normalization.LocalDefect
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import ComplexGeometry.Surface.Normalization.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Equal-value extension from vanishing for a torsion line on a reduced curve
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
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (K : LineCocycle E X κ)

namespace IsCurveNormalization

open CategoryTheory Limits

variable (hz : Subsingleton (moduleCohomology (divisorModule s K) 1))

include d h hr hz

variable {m : ℕ} (hm : 0 < m) {w : X → ℂ}
  (hw : (K.power m).IsSectionAlong S w) (hn : ∀ x ∈ S, w x ≠ 0)

include hm hw hn

theorem extendsEqualValues_of_torsion (x : X) :
    ExtendsEqualValues h.holomorphic x := by
  classical
  intro u hu
  by_cases hx : x ∈ S
  case neg =>
    refine ⟨0,funext fun b ↦ (hx ?_).elim⟩
    exact (show i b.val = x from b.property) ▸ h.mem b.val
  obtain ⟨c,hc⟩ := h.exists_point hx
  let c' : ↥(i ⁻¹' {x}) := ⟨c,hc⟩
  obtain ⟨t,ht⟩ := h.exists_section_mod_fiberPullback d hr K hz (Pi.single x u)
  obtain ⟨a,ha⟩ := ht x
  rw [Pi.single_eq_same] at ha
  have hval (b : B) (hb : i b = x) : t.val b = value (u c') + value a := by
    let y : ↥(i ⁻¹' {x}) := ⟨b,hb⟩
    have he := congrArg value (ha y)
    rw [map_sub,value_sectionGerm,value_fiberPullback,hu y c'] at he
    exact (sub_eq_iff_eq_add'.mp he)
  obtain ⟨g,hg,he⟩ := extend_equal_coeff_on_fiber h.holomorphic h.mem hm hw hn t hx hval
  have hv (b : ↥(i ⁻¹' {x})) : fiberPullback h.holomorphic x (ofFun hg) b =
      sectionGerm t b.val := by
    rcases b with ⟨b,hb⟩
    change i b = x at hb
    subst hb
    change holomorphicGerms.pullback (h.holomorphic b) (ofFun hg) = sectionGerm t b
    rw [pullback_ofFun]
    exact (ofFun_eq_iff _ _).mpr (he b rfl).symm
  refine ⟨ofFun hg - a,funext fun b ↦ ?_⟩
  rw [map_sub,Pi.sub_apply,hv,← ha,sub_sub_cancel]

theorem card_eq_delta_add_one_of_torsion {x : X} (hx : x ∈ S) :
    Nat.card ↥(i ⁻¹' {x}) = h.delta x + 1 := by
  let := h.finiteDimensional_defect d hr.isAnalyticHypersurface x
  exact (h.card_eq_delta_add_one_iff hx).mpr
    (h.extendsEqualValues_of_torsion d hr K hz hm hw hn x)

end IsCurveNormalization

end ComplexGeometry
