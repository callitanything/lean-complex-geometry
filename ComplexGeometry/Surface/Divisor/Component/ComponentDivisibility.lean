module

import ComplexGeometry.Divisor.Residual.CancelSourceHom
public import ComplexGeometry.Surface.Divisor.Component.SupportedWeights
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.LineBundle.Morphism.DivisibilityOn
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction

/-!
# Comparing divisors supported on the same compact hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u v

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι : Type*} {ν : Type v} {κ : Type u} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))

variable (h : {x | a.val x = 0} ⊆ {x | s.val x = 0})

include h in
/-- Divisibility is detected by the orders on the chosen transverse
discs. Neither section has to vanish on the full support. -/
theorem dividesSection_of_weightOn_le {N : LineCocycle E X ν} {t : N.sections}
    (ht : {x | t.val x = 0} ⊆ {x | s.val x = 0})
    (hle : ∀ j, D.weightOn j a ≤ D.weightOn j t) :
    DividesSection a t := by
  classical
  let B := D.of_subset h
  let P : ∀ {μ : Type u} (J : LineCocycle E X μ), J.sections → Prop := fun _ u ↦
    ∀ {ρ : Type v} {R : LineCocycle E X ρ} (r : R.sections),
      {x | r.val x = 0} ⊆ {x | s.val x = 0} →
      (∀ j, D.weightOn j u ≤ D.weightOn j r) → DividesSection u r
  have hp : P K a := by
    refine B.induction P ?_ ?_
    · intro μ J u hu ρ R r _ _
      exact dividesSection_of_nowhere_zero hu r
    · intro μ J u i f _ hu hf ih ρ R r hr hh
      let j : ↥(divisorComponents s) :=
        ⟨i.val,((D.hypersurface.mem_components_iff_of_subset B.hypersurface h).mp i.property).1⟩
      have hrj : j.val ⊆ {x | r.val x = 0} := by
        apply (D.weightOn_pos_iff j hr).mp
        apply lt_of_lt_of_le _ (hh j)
        simp [weightOn,D.order_remove j (hu.trans h) j f hf]
      obtain ⟨g,hg⟩ := ((D.component j).isReduced_reducedSection.dividesSection_iff
        (t := r)).mpr fun _ hx ↦ hrj hx
      have hg' : {x | g.val x = 0} ⊆ {x | s.val x = 0} :=
        fun _ hx ↦ hr (zero_of_residual hg hx)
      have hi : DividesSection f g := by
        apply ih g hg'
        intro k
        have hle' := hh k
        rw [weightOn,weightOn,D.order_remove k (hu.trans h) j f hf,
          D.order_remove k hr j g hg] at hle'
        exact Nat.le_of_add_le_add_right hle'
      rw [← hf,← hg]
      exact hi.mapSections _
  exact hp t ht hle

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
