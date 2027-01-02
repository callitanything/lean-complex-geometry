module

import ComplexGeometry.Surface.Normalization.Genus
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Normalization.TotalDelta
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import ComplexGeometry.Surface.Normalization.Euler

/-! # The normalization of a curve of arithmetic genus one -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] [T2Space B] [CompactSpace X] [ConnectedSpace B]
  {S : Set X} {i : B → X} {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

namespace IsCurveNormalization

/-- The genus and total defect in the two arithmetic-genus-one cases. -/
theorem genus_one_alternatives (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (hr : L.IsReducedSection s S) (hg : arithmeticGenus s = 1) :
    (IsSmoothHypersurface ℂ E S ∧ curveGenus B = 1 ∧ h.totalDelta = 0) ∨
    (¬IsSmoothHypersurface ℂ E S ∧ curveGenus B = 0 ∧ h.totalDelta = 1) := by
  have he := h.arithmeticGenus_eq_curveGenus_add_delta d hr
  have hn := h.totalDelta_nonneg
  by_cases hs : IsSmoothHypersurface ℂ E S
  · have hz := (h.totalDelta_eq_zero_iff d hr.isAnalyticHypersurface).mpr hs
    left
    exact ⟨hs,by omega,hz⟩
  · have hp := (h.totalDelta_pos_iff d hr.isAnalyticHypersurface).mpr hs
    right
    exact ⟨hs,by omega,by omega⟩

omit [ConnectedSpace B] in
/-- Total defect one gives a unique singular point of defect one. -/
theorem unique_delta_one (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (ht : h.totalDelta = 1) :
    ∃ x, x ∈ S \ hypersurfaceRegularLocus E S ∧ h.delta x = 1 ∧
      ∀ y, y ∈ S \ hypersurfaceRegularLocus E S → y = x := by
  classical
  let T := (ha.finite_singular d).toFinset
  have hsum : ∑ x ∈ T, (h.delta x : ℤ) = 1 := by
    simpa [T] using (h.totalDelta_eq_sum d ha).symm.trans ht
  have hn (x : X) : 0 ≤ (h.delta x : ℤ) := Int.natCast_nonneg _
  have hp : 0 < ∑ x ∈ T, (h.delta x : ℤ) := by omega
  obtain ⟨x,hx,hxp⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ ↦ hn x)).mp hp
  have hxs : x ∈ S \ hypersurfaceRegularLocus E S :=
    (h.delta_pos_iff d ha x).mp (by exact_mod_cast hxp)
  have hxle := Finset.single_le_sum (f := fun z ↦ (h.delta z : ℤ)) (fun z _ ↦ hn z) hx
  have hxone : h.delta x = 1 := by omega
  refine ⟨x,hxs,hxone,?_⟩
  intro y hy
  by_contra hne
  have hym : y ∈ T.erase x := by
    apply Finset.mem_erase.mpr
    exact ⟨hne,(ha.finite_singular d).mem_toFinset.mpr hy⟩
  have hypos : 0 < (h.delta y : ℤ) := by
    exact_mod_cast (h.delta_pos_iff d ha y).mpr hy
  have hle := Finset.single_le_sum (f := fun z ↦ (h.delta z : ℤ)) (fun z _ ↦ hn z) hym
  have herase := T.sum_erase_add (fun z ↦ (h.delta z : ℤ)) hx
  omega

omit [ConnectedSpace B] [CompactSpace X] in
/-- At a defect-one point the normalization has one or two branches. -/
theorem branches_of_delta_one (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (x : X) (hx : x ∈ S) (hd : h.delta x = 1) :
    Nat.card ↥(i ⁻¹' {x}) = 1 ∨ Nat.card ↥(i ⁻¹' {x}) = 2 := by
  let := (h.finite x).fintype
  obtain ⟨b,hb⟩ := h.exists_point hx
  let : Nonempty ↥(i ⁻¹' {x}) := ⟨⟨b,hb⟩⟩
  have hp : 0 < Nat.card ↥(i ⁻¹' {x}) := Nat.card_pos
  have hb := h.card_fiber_le d ha x
  omega

omit [ConnectedSpace B] [CompactSpace X] in
/-- A unique defect-one point with two branches is an ordinary node. -/
theorem node_of_unique_delta_one (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (x : X) (hx : x ∈ S) (hd : h.delta x = 1)
    (hu : ∀ y, y ∈ S \ hypersurfaceRegularLocus E S → y = x)
    (hc : Nat.card ↥(i ⁻¹' {x}) = 2) : IsOrdinaryDoublePointAt E S x := by
  classical
  have he (y : X) : ExtendsEqualValues h.holomorphic y := by
    let : FiniteDimensional ℂ (h.defect y) := h.finiteDimensional_defect d ha y
    by_cases hy : y = x
    · subst y
      apply (h.card_eq_delta_add_one_iff hx).mp
      omega
    · have hz : h.delta y = 0 := by
        by_contra hn
        have hs := (h.delta_pos_iff d ha y).mp (Nat.pos_of_ne_zero hn)
        exact hy (hu y hs)
      have hs : Subsingleton (h.defect y) := finrank_zero_iff.mp hz
      intro u _
      exact (subsingleton_fiberQuotient_iff h.holomorphic).mp hs u
  let := (h.finite x).fintype
  let : Nontrivial ↥(i ⁻¹' {x}) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne ↥(i ⁻¹' {x})
  exact h.node_of_two_branches d he a.property b.property (fun heq ↦ hab (Subtype.ext heq))

/-- A singular curve of arithmetic genus one has one singular point with one or two branches;
the two-branch case is a node. -/
theorem genus_one_singular_structure (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (hr : L.IsReducedSection s S)
    (hg : arithmeticGenus s = 1) (hs : ¬IsSmoothHypersurface ℂ E S) :
    curveGenus B = 0 ∧ ∃! x, x ∈ S \ hypersurfaceRegularLocus E S ∧ h.delta x = 1 ∧
      (∀ y, y ∈ S \ hypersurfaceRegularLocus E S → y = x) ∧
      (Nat.card ↥(i ⁻¹' {x}) = 1 ∨
       Nat.card ↥(i ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E S x) := by
  obtain hgood | ⟨_,hgen,htotal⟩ := h.genus_one_alternatives d hr hg
  · exact (hs hgood.1).elim
  obtain ⟨x,hx,hd,hother⟩ := h.unique_delta_one d hr.isAnalyticHypersurface htotal
  have hbranches := h.branches_of_delta_one d hr.isAnalyticHypersurface x hx.1 hd
  refine ⟨hgen,x,⟨hx,hd,hother,?_⟩,?_⟩
  · rcases hbranches with h1 | h2
    · exact .inl h1
    · exact .inr ⟨h2,h.node_of_unique_delta_one d hr.isAnalyticHypersurface x hx.1 hd hother h2⟩
  · intro y hy
    exact hother y hy.1

end IsCurveNormalization
end ComplexGeometry
