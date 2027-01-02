module

import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveIntersections
import ComplexGeometry.Divisor.Arc.ArcOrderMap
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
import ComplexGeometry.Surface.Divisor.Connected.SupportConnected
import ComplexGeometry.Surface.Divisor.Connected.WeightedConnectedness
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Component.ComponentDivisibility

/-!
# Numerical connectedness after division by the common multiplicity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  [Fintype ↥(divisorComponents s)] (hc : IsConnected {x | s.val x = 0})
  (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)

include hc h₀

theorem primitive_numericallyConnected : D.primitiveDivisor.IsNumericallyConnected d := by
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨⟨x,(D.primitive_zero_iff x).mpr hx⟩,?_⟩
  intro μ J t f he ht hf
  have h₁ : {x | t.val x = 0} ⊆ {x | s.val x = 0} :=
    fun x hh ↦ (D.primitive_zero_iff x).mp (zero_of_dividesSection ⟨f,he⟩ hh)
  have h₂ : {x | f.val x = 0} ⊆ {x | s.val x = 0} :=
    fun x hh ↦ (D.primitive_zero_iff x).mp (zero_of_residual he hh)
  let u := fun j ↦ D.weightOn j t
  let v := fun j ↦ D.weightOn j f
  have hu : u ≠ 0 := (D.ne_zero_weightOn_iff h₁).mpr ht
  have hv : v ≠ 0 := (D.ne_zero_weightOn_iff h₂).mpr hf
  have huv : u + v = D.primitiveWeight := by
    funext i
    have ho := f.orderAlong_mapSections t (D.transverse i).1
    rw [he] at ho
    change D.weightOn i t + D.weightOn i f = D.primitiveWeight i
    rw [← D.weightOn_weighted i D.primitiveWeight,weightOn,weightOn,weightOn,ho,
      ENat.toNat_add (D.order_ne_top_of_subset i h₂) (D.order_ne_top_of_subset i h₁),add_comm]
  obtain ⟨e,_⟩ := D.presents_of_subset h₁
  rw [D.degree_eq_weighted_of_subset d h₂,← degree_eq_of_iso _ d e,D.degree_weighted_pair]
  exact IntersectionMatrix.primitive_split_pos (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
      (D.componentMatrix_nonneg d) (D.connected_graph_iff.mpr hc) (D.componentMatrix_pos d) huv hu hv

theorem isNumericallyConnected_iff_multiplicity_eq_one :
    D.IsNumericallyConnected d ↔ D.multiplicity = 1 := by
  have hpos := D.multiplicity_pos hc.nonempty
  have := (D.connected_graph_iff.mpr hc).nonempty
  constructor
  · intro h
    by_contra hn
    let u := D.primitiveWeight
    let v := fun j ↦ (D.multiplicity - 1) * u j
    have he : u + v = D.weight := by
      funext i
      change u i + (D.multiplicity - 1) * u i = _
      rw [add_comm,← Nat.succ_mul,show (D.multiplicity - 1).succ = D.multiplicity by omega]
      exact D.multiplicity_mul_primitiveWeight i
    obtain ⟨j⟩ := (D.connected_graph_iff.mpr hc).nonempty
    have hu : u ≠ 0 := Function.ne_iff.mpr ⟨j,(D.primitiveWeight_pos j).ne'⟩
    have hv : v ≠ 0 := Function.ne_iff.mpr ⟨j,(Nat.mul_pos (by omega :
      0 < D.multiplicity - 1) (D.primitiveWeight_pos j)).ne'⟩
    have hh := ((D.isMConnected_iff_weighted d 1).mp h).2 u v he hu hv
    rw [D.degree_weighted_pair,IntersectionMatrix.primitive_mulVec D.weight_pos
      (D.componentMatrix_mul_weight d h₀),dotProduct_zero] at hh
    exact zero_lt_one.not_ge hh
  · intro h
    apply (D.isMConnected_iff_weighted d 1).mpr
    refine ⟨hc.nonempty,?_⟩
    intro u v he hu hv
    rw [D.degree_weighted_pair]
    have hw : D.weight = D.primitiveWeight := by
      funext i
      simpa only [h,one_mul] using (D.multiplicity_mul_primitiveWeight i).symm
    exact IntersectionMatrix.primitive_split_pos (D.componentMatrix_isSymm d) D.weight_pos (D.componentMatrix_mul_weight d h₀)
      (D.componentMatrix_nonneg d) (D.connected_graph_iff.mpr hc) (D.componentMatrix_pos d) (he.trans hw) hu hv

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
