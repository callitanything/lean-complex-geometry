module

public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Replacing a section on a closed ball
-/

@[expose] public noncomputable section

open ContinuousMap Metric
namespace ComplexGeometry.SurfaceAnalysis

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 650000

/-- Restrict to directions along the boundary of a unit ball. -/
def boundaryDirection (f : C(V,V)) (hf : ∀ z, 1 ≤ ‖z‖ → f z ≠ 0) :
    C(sphere (0 : V) 1, sphere (0 : V) 1) := by
  have h (x : sphere (0 : V) 1) : f x ≠ 0 :=
    hf x (norm_eq_of_mem_sphere x).ge
  exact ⟨fun x ↦ ⟨NormedSpace.normalize (f x),mem_sphere_zero_iff_norm.2
    (NormedSpace.norm_normalize (h x))⟩,
    Continuous.subtype_mk (((f.continuous.comp continuous_subtypeVal).norm.inv₀
      (fun x ↦ norm_ne_zero_iff.mpr (h x))).smul (f.continuous.comp continuous_subtypeVal)) _⟩

/-- Extend the boundary norms by a strictly positive continuous function
and keep the old field unchanged outside the open ball. -/
theorem replace_in_ball (f : C(V,V)) (hf : ∀ z, 1 ≤ ‖z‖ → f z ≠ 0)
    (G : C(closedBall (0 : V) 1, sphere (0 : V) 1))
    (hG : ∀ y : sphere (0 : V) 1,
      G ⟨y, sphere_subset_closedBall y.property⟩ = boundaryDirection f hf y) :
    ∃ g : C(V,V), (∀ z, g z ≠ 0) ∧ ∀ z, 1 ≤ ‖z‖ → g z = f z := by
  classical
  let u : closedBall (0 : V) 1 → V := fun z ↦
    max (1 - ‖z.val‖) ‖f z‖ • (G z).val
  have hu : Continuous u := by
    unfold u
    exact ((continuous_const.sub continuous_subtypeVal.norm).max
        (f.continuous.comp continuous_subtypeVal).norm).smul
      (continuous_subtypeVal.comp G.continuous)
  have h0 (x : closedBall (0 : V) 1) : u x ≠ 0 := by
    have h : 0 < max (1 - ‖x.val‖) ‖f x‖ := by
      rcases lt_or_ge ‖x.val‖ 1 with h|h
      · exact lt_max_of_lt_left (sub_pos.mpr h)
      · exact lt_max_of_lt_right (norm_pos_iff.mpr (hf _ h))
    exact smul_ne_zero h.ne' (ne_zero_of_mem_unit_sphere (G x))
  let g : V → V := fun x ↦ if h : x ∈ closedBall (0 : V) 1 then u ⟨x,h⟩ else f x
  have hout (x : V) (hx : 1 ≤ ‖x‖) : g x = f x := by
    by_cases h : x ∈ closedBall (0 : V) 1
    · have hx1 := le_antisymm (mem_closedBall_zero_iff.mp h) hx
      let y : sphere (0 : V) 1 := ⟨x,mem_sphere_zero_iff_norm.2 hx1⟩
      have eq : (G ⟨x,h⟩).val = NormedSpace.normalize (f x) :=
        congrArg Subtype.val (hG y)
      unfold g
      rw [dite_eq_left h]
      change max (1 - ‖x‖) ‖f x‖ • (G ⟨x,h⟩).val = _
      rw [eq, hx1, sub_self,max_eq_right (norm_nonneg _), NormedSpace.norm_smul_normalize]
    · exact dite_eq_right h
  have hu' : ContinuousOn g (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hu.congr (fun x ↦ by change u x = g x.val; unfold g; rw [dite_eq_left x.property])
  have hv : ContinuousOn g {x | 1 ≤ ‖x‖} :=
    f.continuous.continuousOn.congr (fun x hx ↦ hout x hx)
  have hg : Continuous g := by
    have hj := hu'.union_of_isClosed hv isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    rw [show closedBall (0 : V) 1 ∪ {x | 1 ≤ ‖x‖} = Set.univ from
      Set.eq_univ_of_forall fun x ↦ (le_total ‖x‖ 1).imp_left mem_closedBall_zero_iff.mpr] at hj
    exact continuousOn_univ.mp hj
  refine ⟨⟨g,hg⟩,fun x ↦ ?_,hout⟩
  change g x ≠ 0
  by_cases h : x ∈ closedBall (0 : V) 1
  · rw [show g x = u ⟨x,h⟩ from dite_eq_left h]
    exact h0 _
  · have h' := (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h)).le
    rw [hout x h']
    exact hf x h'

end ComplexGeometry.SurfaceAnalysis
