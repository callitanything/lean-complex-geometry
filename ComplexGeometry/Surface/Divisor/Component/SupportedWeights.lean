module

import ComplexGeometry.Surface.Divisor.Component.ReducedComponentSplit
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# Degrees of effective divisors with support in one compact curve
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
  [T2Space X] (d : finrank ℂ E = 2)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
include D in
theorem of_subset (h : {x | a.val x = 0} ⊆ {x | s.val x = 0}) : IsCompactDivisor a :=
  ⟨D.dense.mono (show {x | s.val x ≠ 0} ⊆ {x | a.val x ≠ 0} from
      fun _ hx he ↦ hx (h he)),
    D.compact.of_isClosed_subset (isClosed_equal a 0) h⟩

/-- The order of a section on a chosen transversal. For sections
supported on this curve it depends only on the component. -/
def weightOn (a : K.sections) : ℕ := (K.orderAlong a (D.arc C)).toNat

variable (h : {x | a.val x = 0} ⊆ {x | s.val x = 0})

omit [T2Space X] in
include h in
theorem weightOn_pos_iff :
    0 < D.weightOn C a ↔ C.val ⊆ {x | a.val x = 0} := by
  have ht := D.order_ne_top_of_subset C h
  have he := D.hypersurface.mem_iff_component_subset (D.of_subset h).hypersurface h
    C.property (D.transverse C) (D.arc_mem C)
  rw [← he]
  change 0 < (K.orderAlong a (D.arc C)).toNat ↔ a.val (D.arc C 0) = 0
  constructor
  · intro hp
    by_contra hn
    rw [(orderAlong_eq_zero (D.transverse C).1).mpr hn,ENat.toNat_zero] at hp
    exact (lt_irrefl _) hp
  · exact fun hz ↦ ENat.toNat_pos
      (fun e ↦ ((orderAlong_eq_zero (D.transverse C).1).mp e) hz) ht

theorem degree_eq_sum_of_subset (N : LineCocycle E X ν) [Fintype ↥(divisorComponents s)] :
    (D.of_subset h).degree d N =
      ∑ j : ↥(divisorComponents s), (D.weightOn j a : ℤ) *
        N.degreeOnCurve (D.normalization j d).holomorphic := by
  let B := D.of_subset h
  let := B.finite.fintype
  let e : ↥(divisorComponents a) → ↥(divisorComponents s) := fun j ↦
    ⟨j.val,((D.hypersurface.mem_components_iff_of_subset B.hypersurface h).mp j.property).1⟩
  rw [B.degree_eq_sum]
  refine Fintype.sum_of_injective e (fun _ _ he ↦ Subtype.ext (congrArg (fun z : ↥(divisorComponents s) ↦ z.val) he)) _ _
    (fun i hi ↦ ?_) (fun j ↦ ?_)
  · have hn : ¬ 0 < D.weightOn i a := by
      intro hp
      exact hi ⟨⟨i.val,(D.hypersurface.mem_components_iff_of_subset B.hypersurface h).mpr
        ⟨i.property,(D.weightOn_pos_iff i h).mp hp⟩⟩,rfl⟩
    simp [Nat.eq_zero_of_not_pos hn]
  · have hw : B.weight j = D.weightOn (e j) a :=
      B.weight_eq_of_subset j D.hypersurface h (D.transverse (e j)) (D.arc_mem (e j))
    rw [hw]
    exact congrArg _ ((B.normalization j d).degree_eq d (B.component j)
      (D.normalization (e j) d).isNormalization N)

theorem degree_decomposition (he : b.mapSections a = s) (N : LineCocycle E X ν) :
    D.degree d N = (D.first he).degree d N + (D.residual he).degree d N := by
  let := D.finite.fintype
  have ha : {x | a.val x = 0} ⊆ {x | s.val x = 0} :=
    fun _ hx ↦ zero_of_dividesSection ⟨b,he⟩ hx
  have hb : {x | b.val x = 0} ⊆ {x | s.val x = 0} :=
    fun _ hx ↦ zero_of_residual he hx
  rw [D.degree_eq_sum,D.degree_eq_sum_of_subset d ha,D.degree_eq_sum_of_subset d hb,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.weight_eq_add_of_factor j he,Nat.cast_add,add_mul]
  rfl

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
