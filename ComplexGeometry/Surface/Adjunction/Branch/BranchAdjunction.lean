module

public import ComplexGeometry.Manifold.Chart.ChartArea
public import ComplexGeometry.Algebra.AlternatingForm.PlaneArea
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.Divisor.NormalBundle.NormalChart
public import ComplexGeometry.LineBundle.Section.Differential.Normal
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# Adjunction along the normalization of an immersed curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (e : Basis (Fin 2) ℂ E) (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ b, Injective (modelDifferential ℂ E i b)) (hz : ∀ b, s.val (i b) = 0)

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] in
include hi hinj hz in
theorem exists_branchMultiplier (b : B) :
    ∃ z : ℂ, ∀ v, z * planeArea e (modelDifferential ℂ E i b 1) v =
      sectionDifferential s (i b) v := by
  apply planeArea_covector
  · exact (map_ne_zero_iff _ (hinj b)).mpr one_ne_zero
  · exact DFunLike.congr_fun (sectionDifferential_comp_eq_zero s hi hz b) 1

/-- The multiplier of the plane area form along a parametrized branch.
It may vanish where the image meets a second branch. -/
def branchMultiplier (b : B) : ℂ := (exists_branchMultiplier s e hi hinj hz b).choose

omit [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] in
theorem branchMultiplier_eq (b : B) (v : E) :
    branchMultiplier s e hi hinj hz b * planeArea e (modelDifferential ℂ E i b 1) v =
      sectionDifferential s (i b) v := (exists_branchMultiplier s e hi hinj hz b).choose_spec v

variable [FiniteDimensional ℂ E]

theorem branchMultiplier_coeff {a x : B} (ha : x ∈ (chartAt ℂ a).source)
    (hm : i x ∈ (chartAt E (i a)).source) (v : E) :
    ((canonicalLine ℂ B).homLine (((canonicalLine E X).tensor L).pullback hi)).coeff
        (branchMultiplier s e hi hinj hz) (a,(i a,L.indexAt (i a))) x *
      planeArea e (chartDifferential ℂ E i a x 1) v =
      normalChart (L.pullback hi) i (sectionDifferential s ∘ i) a x v := by
  rw [homLine_coeff,planeArea_chartDifferential e ha hm]
  change transition E (i x) (i a) (i x) * L.factor (L.indexAt (i x)) (L.indexAt (i a)) (i x) *
      branchMultiplier s e hi hinj hz x / transition ℂ x a x * _ =
      L.factor (L.indexAt (i x)) (L.indexAt (i a)) (i x) *
        sectionDifferential s (i x) ((preferredToChart hm).symm v)
  rw [← branchMultiplier_eq s e hi hinj hz]
  have ht := transition_comp hm (mem_chart_source E (i x)) hm
  rw [transition_self hm] at ht
  have hc := transition_ne_zero (mem_chart_source ℂ x) ha
  field_simp
  linear_combination - L.factor (L.indexAt (i x)) (L.indexAt (i a)) (i x) *
    branchMultiplier s e hi hinj hz x *
    planeArea e (modelDifferential ℂ E i x 1) ((preferredToChart hm).symm v) * ht

/-- Adjunction in the direction from the canonical line of the parameter
curve to the pullback of the ambient adjoint line. -/
def branchAdjunction :
    (canonicalLine ℂ B).Hom (((canonicalLine E X).tensor L).pullback hi) := by
  refine ⟨branchMultiplier s e hi hinj hz, mem_sections_iff_at_index .. |>.mpr ?_⟩
  intro a
  obtain ⟨v,hv⟩ := planeArea_exists_ne_zero e
    (show modelDifferential ℂ E i a 1 ≠ 0 from (map_ne_zero_iff _ (hinj a)).mpr one_ne_zero)
  have hk := contMDiffAt_planeArea e (contMDiffAt_chartDifferential
    (hi.contMDiffAt (x := a)) 1) v
  have hn : planeArea e (chartDifferential ℂ E i a a 1) v ≠ 0 := by
    rwa [chartDifferential_at_center]
  apply ((contMDiffAt_sectionDifferential_along s hi hz a v).div₀ hk hn).congr_of_eventuallyEq
  filter_upwards [NormalProjection.eventually_chart (L := L.pullback hi) hi a,
    hk.continuousAt.eventually_ne hn] with x h hx
  exact (eq_div_iff hx).mpr (branchMultiplier_coeff s e hi hinj hz h.1 h.2.1 v)

@[simp]
theorem branchAdjunction_apply (b : B) :
    (branchAdjunction s e hi hinj hz).val b = branchMultiplier s e hi hinj hz b := rfl

end LineCocycle

end ComplexGeometry
