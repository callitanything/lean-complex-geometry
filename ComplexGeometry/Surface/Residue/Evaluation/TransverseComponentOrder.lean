module

import ComplexGeometry.AnalyticSet.Component.ContainedComponents
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.Divisor.Arc.ArcOrder
import ComplexGeometry.AnalyticSet.Arc.ComponentArc
import ComplexGeometry.AnalyticSet.Arc.TransverseOrder
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Divisor.Arc.ArcOrderMap
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Surface.Normalization.Intersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Independence of transversal order along a component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

universe u

variable {E : Type} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S Z : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}
  {c c' : ℂ → X}

namespace LineCocycle

variable (hZ : IsAnalyticHypersurface E Z) (hs : S ∈ analyticComponents E Z)
  (hc : IsTransverseArc E Z c) (hx : c 0 ∈ S)
  (hc' : IsTransverseArc E Z c') (hx' : c' 0 ∈ S)

include hZ hs hc hx hc' hx' in
theorem orderAlong_eq_transverse (hd : Dense {x | s.val x ≠ 0}) (ht : {x | s.val x = 0} ⊆ Z) :
    L.orderAlong s c = L.orderAlong s c' := by
  obtain ⟨J,r,hr⟩ := (hZ.component hs).exists_reduced_section
  have hr₁ := (hr.orderAlong_eq_one_iff hc.1).mpr
    (((hZ.transverse_iff_of_mem_component hs hx).mp hc).1)
  have hr₂ := (hr.orderAlong_eq_one_iff hc'.1).mpr
    (((hZ.transverse_iff_of_mem_component hs hx').mp hc').1)
  have claim (n : ℕ) : ∀ {κ : Type u} {K : LineCocycle E X κ} (a : K.sections),
      Dense {x | a.val x ≠ 0} → {x | a.val x = 0} ⊆ Z →
      (K.orderAlong a c).toNat = n → K.orderAlong a c = K.orderAlong a c' := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro κ K a hda hta hn
      have hT := isAnalyticHypersurface_of_dense_nonzero hda
      by_cases hU : S ⊆ {x | a.val x = 0}
      · obtain ⟨b,rfl⟩ := (hr.dividesSection_iff (t := a)).mpr (fun _ hy ↦ hU hy)
        have hbz : {x | b.val x = 0} ⊆ Z :=
          fun _ hy ↦ hta (zero_of_residual rfl hy)
        have hbt := orderAlong_ne_top_of_eventually_ne_zero (s := b) hc.1
          (hc.eventually_notMem.mono fun _ hy hb ↦ hy (hbz hb))
        rw [b.orderAlong_mapSections r hc.1,hr₁,ENat.toNat_add hbt (by simp)] at hn
        have hlt : ((J.homLine K).orderAlong b c).toNat < n := by
          rw [← hn,ENat.toNat_one]; omega
        rw [b.orderAlong_mapSections r hc.1,b.orderAlong_mapSections r hc'.1,hr₁,hr₂,
          ih _ hlt b (dense_nonzero_factors rfl hda).2 hbz rfl]
      · rw [(orderAlong_eq_zero hc.1).mpr
          (fun h ↦ hU ((hZ.mem_iff_component_subset hT hta hs hc hx).mp h)),
          (orderAlong_eq_zero hc'.1).mpr
          (fun h ↦ hU ((hZ.mem_iff_component_subset hT hta hs hc' hx').mp h))]
  exact claim _ s hd ht rfl

end LineCocycle

end ComplexGeometry
