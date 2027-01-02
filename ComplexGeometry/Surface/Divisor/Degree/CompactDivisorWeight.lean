module

public import ComplexGeometry.Surface.Residue.Evaluation.TransverseComponentOrder
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.AnalyticSet.Arc.ComponentArc
public import ComplexGeometry.AnalyticSet.Component.ContainedComponents
public import ComplexGeometry.Divisor.Arc.ArcOrderMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Tactic.TypeStar

/-!
# Positive multiplicities of components of a compact effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))

/-- A transverse disc germ centered on one component and avoiding the others. -/
def arc : ℂ → X := (D.hypersurface.exists_transverseArc_component C.property).choose

theorem arc_mem : D.arc C 0 ∈ C.val :=
  (D.hypersurface.exists_transverseArc_component C.property).choose_spec.1

theorem transverse : IsTransverseArc E {x | s.val x = 0} (D.arc C) :=
  (D.hypersurface.exists_transverseArc_component C.property).choose_spec.2

theorem order_ne_top : L.orderAlong s (D.arc C) ≠ ⊤ :=
  orderAlong_ne_top_of_eventually_ne_zero (D.transverse C).1 (D.transverse C).eventually_notMem

/-- The multiplicity of a component, computed on any transverse germ. -/
def weight : ℕ := (L.orderAlong s (D.arc C)).toNat

theorem weight_pos : 0 < D.weight C :=
  ENat.toNat_pos (fun he ↦ ((orderAlong_eq_zero (D.transverse C).1).mp he)
    (component_zero C (D.arc_mem C))) (D.order_ne_top C)

theorem weight_eq {c : ℂ → X} (hc : IsTransverseArc E {x | s.val x = 0} c) (hx : c 0 ∈ C.val) :
    D.weight C = (L.orderAlong s c).toNat :=
  congrArg ENat.toNat (orderAlong_eq_transverse D.hypersurface C.property (D.transverse C)
    (D.arc_mem C) hc hx D.dense (Subset.refl _))

theorem weight_eq_of_subset {c : ℂ → X} (hS : IsAnalyticHypersurface E S)
    (hi : {x | s.val x = 0} ⊆ S) (hc : IsTransverseArc E S c) (hx : c 0 ∈ C.val) :
    D.weight C = (L.orderAlong s c).toNat := by
  have hC := (hS.mem_components_iff_of_subset D.hypersurface hi).mp C.property
  exact D.weight_eq C (hS.transverse_of_subset D.hypersurface hi hC.1 hc hx hC.2) hx

theorem weight_of_reduced (hr : L.IsReducedSection s S) : D.weight C = 1 := by
  have he : {x | s.val x = 0} = S := Set.ext (hr.eq_zero_iff)
  subst S
  rw [weight,(hr.orderAlong_eq_one_iff (D.transverse C).1).mpr (D.transverse C),ENat.toNat_one]

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
