module

import ComplexGeometry.Surface.Divisor.Component.ComponentDegreeSign
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# Proper intersection is equivalent to not containing any whole component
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

include D d in
theorem finite_commonZeros_iff :
    (commonZeros s a).Finite ↔
      ∀ U : ↥(divisorComponents s), ∃ x ∈ U.val, a.val x ≠ 0 := by
  constructor
  · intro hf j
    by_contra! hz
    have hs : j.val ⊆ commonZeros s a := fun _ hx ↦ ⟨component_zero j hx,hz _ hx⟩
    let Y := D.normalization j d
    obtain ⟨y⟩ := (inferInstance : Nonempty Y.Source)
    have hi := Y.isNormalization.eventually_ne y
    have hh := isolatedCommonZeroAt_of_finite (Y.map y) hf
    have he := (Y.holomorphic y).continuousAt.eventually hh
    have : (𝓝[≠] y).NeBot := nhdsNE_neBot_curve y
    obtain ⟨z,hz',he'⟩ := (hi.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hz' (he' (hs (Y.mem z)).1 (hs (Y.mem z)).2)
  intro ht
  let P := fun j : ↥(divisorComponents s) ↦ D.normalization j d
  let Z := fun j ↦ {y : (P j).Source | a.val ((P j).map y) = 0}
  have hz (j) : (Z j).Finite :=
    (K.pullback (P j).holomorphic).finite_zeroSet (D.pullback_component_ne_zero j d ht)
  have : Finite ↥(divisorComponents s) := D.finite.to_subtype
  apply (Set.finite_iUnion (fun j ↦ (hz j).image (P j).map)).subset
  intro x hx
  obtain ⟨j,hj⟩ := D.exists_component hx.1
  obtain ⟨y,rfl⟩ := (P j).isNormalization.exists_point hj
  exact mem_iUnion.mpr ⟨j,y,hx.2,rfl⟩

include D d in
theorem finite_commonZeros_of_irreducible (hr : K.IsReducedSection a S)
    (hi : IsIrreducibleAnalyticSubset E S) (h : ¬ S ⊆ {x | s.val x = 0}) :
    (commonZeros s a).Finite :=
  (D.finite_commonZeros_iff d).mpr (D.no_common_component_of_irreducible hr hi h)

omit [T2Space X] in
theorem reducedZeros :
    {x | (D.component C).reducedSection.val x = 0} = C.val :=
  Set.ext (D.component C).isReduced_reducedSection.eq_zero_iff

omit [T2Space X] in
theorem componentDivisor : IsCompactDivisor (D.component C).reducedSection :=
  ⟨(D.component C).isReduced_reducedSection.dense_nonzero,
    by rw [D.reducedZeros C]; exact D.compact_component C⟩

include D d in
theorem finite_inter_components (U : ↥(divisorComponents s)) (hne : C ≠ U) :
    (C.val ∩ U.val).Finite := by
  have hr := (D.component C).isReduced_reducedSection
  have hu := (D.component U).isReduced_reducedSection
  have hh := D.componentDivisor C
  have he : ¬ U.val ⊆ {x | (D.component C).reducedSection.val x = 0} := by
    rw [D.reducedZeros C]
    intro h
    exact hne (Subtype.ext (Subset.antisymm (U.property.2 C.property.1 h) h))
  exact (hh.finite_commonZeros_of_irreducible d hu U.property.1.1 he).subset
    fun x hx ↦ ⟨(hr.eq_zero_iff x).mpr hx.1,(hu.eq_zero_iff x).mpr hx.2⟩

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
