module

public import ComplexGeometry.Surface.Divisor.Connected.ResidualIntersection
import ComplexGeometry.Divisor.Arc.ArcOrderMap
import ComplexGeometry.Divisor.Arc.ArcOrderSum

/-!
# A component of multiplicity one belongs to only one summand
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

theorem weight_eq_add_of_factor (he : b.mapSections a = s) :
    D.weight C = (K.orderAlong a (D.arc C)).toNat +
      ((K.homLine L).orderAlong b (D.arc C)).toNat := by
  have htop := D.order_ne_top C
  have hm := b.orderAlong_mapSections a (D.transverse C).1
  rw [he] at hm
  have ht := orderAlong_mapSections_ne_top b a (D.transverse C).1 (by rwa [he])
  rw [weight,hm,ENat.toNat_add ht.1 ht.2,add_comm]

theorem weight_one_excludes_common (he : b.mapSections a = s) (hC : D.weight C = 1)
    (ha : ∀ x ∈ C.val, a.val x = 0) (hb : ∀ x ∈ C.val, b.val x = 0) : False := by
  have h := orderAlong_mapSections_ne_top b a (D.transverse C).1 (by
    rw [he]
    exact D.order_ne_top C)
  have h₁ := ENat.toNat_pos
    (fun e ↦ ((orderAlong_eq_zero (D.transverse C).1).mp e) (ha _ (D.arc_mem C))) h.2
  have h₂ := ENat.toNat_pos
    (fun e ↦ ((orderAlong_eq_zero (D.transverse C).1).mp e) (hb _ (D.arc_mem C))) h.1
  rw [D.weight_eq_add_of_factor C he] at hC
  omega

include D in
theorem subset_or_subset_of_factor (he : b.mapSections a = s) :
    (∀ x ∈ C.val, a.val x = 0) ∨ (∀ x ∈ C.val, b.val x = 0) := by
  have hsub : C.val ⊆ {x | a.val x = 0} ∪ {x | b.val x = 0} := by
    intro x hx
    have h := component_zero C hx
    rw [← he,Hom.mapSections_apply,mul_eq_zero] at h
    exact h.symm
  exact (C.property.1.1.subset_or_subset (D.first he).hypersurface.isAnalyticSubset
    (D.residual he).hypersurface.isAnalyticSubset hsub).imp
      (fun h _ hx ↦ h hx) (fun h _ hx ↦ h hx)

theorem excludes_residualComponent (he : b.mapSections a = s) (hC : D.weight C = 1)
    (ha : ∀ x ∈ C.val, a.val x = 0) (j : ↥(divisorComponents b)) :
    D.residualComponent he j ≠ C := by
  rintro rfl
  exact D.weight_one_excludes_common _ he hC ha (fun _ hx ↦ component_zero j hx)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
