module

public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Independence
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseFormIntegral

/-!
# Integration and changes of model coordinates

The integral of a top-degree scalar form is unchanged by relabeling its displays.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle HolBundle.Presentation TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ} (e e' : E ≃L[ℂ] (Fin n → ℂ))

namespace ComplexGeometry.SerreDuality

private theorem relabel_unit_evaluate (v : (trivialData E M e).Form ⊤ n n)
    (a : (trivialData E M e').Inside ⊤) {x : M} (hx : x ∈ a.val.base) :
    Bidegree.evaluate a.val.domain (a.val.e x)
      ((ScalarForm.multiply (coordinateAtlas E M e')).localWedge (relabel e e' v)
        (ScalarForm.unitForm (coordinateAtlas E M e') ⊤) ⟨ScalarForm.display a.val, a.property⟩) =
    Bidegree.evaluate a.val.domain (a.val.e x)
      ((ScalarForm.multiply (coordinateAtlas E M e)).localWedge v
        (ScalarForm.unitForm (coordinateAtlas E M e) ⊤)
        ⟨ScalarForm.display (relabelDisplay e e' a.val), a.property⟩) := by
  have h₁ := ScalarForm.evaluate_multiply_unitForm (relabel e e' v) a hx
  have h₂ := ScalarForm.evaluate_multiply_unitForm v
    (⟨relabelDisplay e e' a.val, a.property⟩ : (trivialData E M e).Inside ⊤) hx
  exact h₁.trans ((point_relabel e e' v (ScalarForm.display a.val) x 0).trans h₂.symm)

private theorem relabel_cancel_volume
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e'))
    (α : (trivialData E M e).BaseForm ⊤) (α' : (trivialData E M e').BaseForm ⊤)
    (a : (trivialData E M e').Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain)
    (h : Bidegree.evaluate a.val.domain z (α'.val a) =
      Bidegree.evaluate a.val.domain z (α.val ⟨relabelDisplay e e' a.val, a.property⟩)) :
    (HodgeVolume.factor g' a.val.e z : ℂ) * Hodge.value g' α' (a.val.e.symm z) =
    (HodgeVolume.factor g a.val.e z : ℂ) * Hodge.value g α (a.val.e.symm z) := by
  have h₁ := Hodge.cancel_volume g' α' a hz
  have h₂ := Hodge.cancel_volume g α
    (⟨relabelDisplay e e' a.val, a.property⟩ : (trivialData E M e).Inside ⊤) hz
  exact h₁.trans ((congrArg (fun t ↦ 2 ^ a.val.dim * Bidegree.density a.val.dim t) h).trans h₂.symm)

private def unitWedge (v : (trivialData E M e).Form ⊤ n n) :
    (trivialData E M e).BaseForm ⊤ :=
  (ScalarForm.multiply (coordinateAtlas E M e)).wedge v
    (ScalarForm.unitForm (coordinateAtlas E M e) ⊤)

private theorem relabel_unit_cancel_volume
    (v : (trivialData E M e).Form ⊤ n n)
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e'))
    (a : (trivialData E M e').Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    (HodgeVolume.factor g' a.val.e z : ℂ) * Hodge.value g' (unitWedge e' (relabel e e' v)) (a.val.e.symm z) =
    (HodgeVolume.factor g a.val.e z : ℂ) * Hodge.value g (unitWedge e v) (a.val.e.symm z) := by
  let b : (trivialData E M e').Inside ⊤ := ⟨ScalarForm.display a.val, a.property⟩
  apply relabel_cancel_volume e e' g g' (unitWedge e v) (unitWedge e' (relabel e e' v)) b hz
  have h := relabel_unit_evaluate e e' v a (a.val.from_domain hz)
  rw [a.val.e.right_inv hz.1] at h
  exact h

open MeasureTheory
variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
private theorem relabel_unit_integral_subset
    (v : (trivialData E M e).Form ⊤ n n)
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e'))
    (a : (trivialData E M e').Inside ⊤) {S : Set M} (hs : MeasurableSet S)
    (hS : S ⊆ a.val.base) :
    ∫ x in S, Hodge.value g' (unitWedge e' (relabel e e' v)) x ∂HodgeVolume.dV g' =
      ∫ x in S, Hodge.value g (unitWedge e v) x ∂HodgeVolume.dV g := by
  have hc : S ⊆ a.val.e.source := fun _ hx ↦ a.val.source (hS hx)
  have h₁ := HodgeVolume.integral_subset g' a.val.admitted hs hc
    (Hodge.value_continuous g' (unitWedge e' (relabel e e' v))).stronglyMeasurable
  have h₂ := HodgeVolume.integral_subset g (admits_of_admits e e' a.val.admitted) hs hc
    (Hodge.value_continuous g (unitWedge e v)).stronglyMeasurable
  rw [h₁, h₂]
  have hm : MeasurableSet (a.val.e.target ∩ a.val.e.symm ⁻¹' S) := by
    rw [← a.val.e.image_eq_target_inter_inv_preimage hc]
    exact HodgeVolume.measurable_image a.val.e hs hc
  apply setIntegral_congr_fun hm
  intro z hz
  exact relabel_unit_cancel_volume e e' v g g' a ⟨hz.1, hS hz.2⟩

private theorem integral_eq_of_open_cover {Y ι : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (U : ι → Set Y) (hU : ∀ i, IsOpen (U i))
    (hcover : Set.univ ⊆ ⋃ i, U i) {μ ν : Measure Y} {f g : Y → ℂ}
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hloc : ∀ i S, MeasurableSet S → S ⊆ U i → ∫ x in S, f x ∂μ = ∫ x in S, g x ∂ν) :
    ∫ x, f x ∂μ = ∫ x, g x ∂ν := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hfull : (⋃ i ∈ t, U i) = Set.univ := Set.eq_univ_of_forall (fun x ↦ ht (Set.mem_univ x))
  have hm (i : ι) : MeasurableSet (U i) := (hU i).measurableSet
  have hsum₁ := integral_biUnion_eq_sum_powerset (μ := μ) (f := f) (t := t)
    (fun i _ ↦ hm i) (fun _ _ ↦ hf.integrableOn)
  have hsum₂ := integral_biUnion_eq_sum_powerset (μ := ν) (f := g) (t := t)
    (fun i _ ↦ hm i) (fun _ _ ↦ hg.integrableOn)
  rw [hfull, setIntegral_univ] at hsum₁ hsum₂
  rw [hsum₁, hsum₂]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hu).2
  congr 1
  apply hloc i
  · exact u.measurableSet_biInter (fun j _ ↦ hm j)
  · exact Set.biInter_subset_of_mem hi

private theorem relabel_unit_integral
    (v : (trivialData E M e).Form ⊤ n n)
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e')) :
    Hodge.integral g' (unitWedge e' (relabel e e' v)) = Hodge.integral g (unitWedge e v) := by
  have hc₁ : Hodge.Carried (unitWedge e' (relabel e e' v)) Set.univ := by
    intro _ _ _ h
    exact (h (Set.mem_univ _)).elim
  have hc₂ : Hodge.Carried (unitWedge e v) Set.univ := by
    intro _ _ _ h
    exact (h (Set.mem_univ _)).elim
  have hi₁ := Hodge.Carried.integrable g' hc₁ isCompact_univ
  have hi₂ := Hodge.Carried.integrable g hc₂ isCompact_univ
  unfold Hodge.integral
  apply integral_eq_of_open_cover (fun a : (trivialData E M e').Inside ⊤ ↦ (a.val.base : Set M))
    (fun a ↦ a.val.base.isOpen) ?_ hi₁ hi₂
  · intro a S hs hS
    exact relabel_unit_integral_subset e e' v g g' a hs hS
  · intro x _
    obtain ⟨a, ha⟩ := Hodge.inside (trivialData E M e') (show x ∈ (⊤ : Opens M) from trivial)
    exact Set.mem_iUnion.mpr ⟨a, ha⟩

/-- On a compact Hausdorff complex manifold, integration of a top-degree scalar form paired with
one is unchanged by relabeling its coordinate displays. The metrics may be chosen independently.
The manifold lies in `Type`, as required by the atlas construction. -/
theorem scalarIntegral_relabel
    (v : (trivialData E M e).Form ⊤ n n)
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e')) :
    (ScalarForm.multiply (coordinateAtlas E M e')).integrate g' (relabel e e' v)
      (ScalarForm.unitForm (coordinateAtlas E M e') ⊤) =
    (ScalarForm.multiply (coordinateAtlas E M e)).integrate g v
      (ScalarForm.unitForm (coordinateAtlas E M e) ⊤) := by
  exact relabel_unit_integral e e' v g g'

end ComplexGeometry.SerreDuality
