module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.ThreeCurves
import ComplexGeometry.Surface.Intersection.Curve.ZeroBettiSingular
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurvePairSection
import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Curves and the anticanonical line on class VII surfaces
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle CategoryTheory
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {S T U : Set X}

/-- Three pairwise distinct irreducible curves cannot occur on such a surface. -/
theorem IsClassVII.not_three_irreducible_curves
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hiS : IsIrreducibleAnalyticSubset E S)
    (hT : IsAnalyticHypersurface E T) (hiT : IsIrreducibleAnalyticSubset E T)
    (hU : IsAnalyticHypersurface E U) (hiU : IsIrreducibleAnalyticSubset E U)
    (hneST : S ≠ T) (hneSU : S ≠ U) (hneTU : T ≠ U) : False := by
  have eS : {x | hS.reducedSection.val x = 0} = S := Set.ext hS.isReduced_reducedSection.eq_zero_iff
  have eT : {x | hT.reducedSection.val x = 0} = T := Set.ext hT.isReduced_reducedSection.eq_zero_iff
  have eU : {x | hU.reducedSection.val x = 0} = U := Set.ext hU.isReduced_reducedSection.eq_zero_iff
  apply not_three_disjoint_curves_of_classVII (eS.symm ▸ hS.isReduced_reducedSection)
    (eT.symm ▸ hT.isReduced_reducedSection) (eU.symm ▸ hU.isReduced_reducedSection)
    (eS.symm ▸ hiS) (eT.symm ▸ hiT) (eU.symm ▸ hiU) _ _ _ hVII ha hb
  · rw [eS,eT]
    exact hS.disjoint_of_irreducible_bettiNumber_eq_zero hVII.1.dimension hb hT hiS hiT hneST
  · rw [eS,eU]
    exact hS.disjoint_of_irreducible_bettiNumber_eq_zero hVII.1.dimension hb hU hiS hiU hneSU
  · rw [eT,eU]
    exact hT.disjoint_of_irreducible_bettiNumber_eq_zero hVII.1.dimension hb hU hiT hiU hneTU

/-- The set of all irreducible curves has at most two members. -/
theorem IsClassVII.irreducible_curves_encard_le_two
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0) :
    {S : Set X | IsAnalyticHypersurface E S ∧ IsIrreducibleAnalyticSubset E S}.encard ≤ 2 := by
  classical
  let C : Set (Set X) := {S | IsAnalyticHypersurface E S ∧ IsIrreducibleAnalyticSubset E S}
  change C.encard ≤ 2
  by_cases h : ∃ S ∈ C, ∃ T ∈ C, S ≠ T
  · obtain ⟨S,hS,T,hT,hne⟩ := h
    have hsub : C ⊆ {S,T} := by
      intro U hU
      by_cases huS : U = S
      · simp [huS]
      by_cases huT : U = T
      · simp [huT]
      exact (hVII.not_three_irreducible_curves ha hb hS.1 hS.2 hT.1 hT.2 hU.1 hU.2
        hne (Ne.symm huS) (Ne.symm huT)).elim
    exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_pair hne])
  · have hs : C.Subsingleton := by
      intro S hS T hT
      by_contra hn
      exact h ⟨S,hS,T,hT,hn⟩
    exact (Set.encard_le_one_iff_subsingleton.mpr hs).trans (by norm_num)

/-- With two distinct irreducible curves, their sum is anticanonical. -/
theorem IsClassVII.anticanonical_of_two_irreducible_curves
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hiS : IsIrreducibleAnalyticSubset E S)
    (hT : IsAnalyticHypersurface E T) (hiT : IsIrreducibleAnalyticSubset E T)
    (hne : S ≠ T) :
    ((canonicalLine E X).tensor (hS.reducedLine.tensor hT.reducedLine)).IsTrivial := by
  have eS : {x | hS.reducedSection.val x = 0} = S := Set.ext hS.isReduced_reducedSection.eq_zero_iff
  have eT : {x | hT.reducedSection.val x = 0} = T := Set.ext hT.isReduced_reducedSection.eq_zero_iff
  have hrS : hS.reducedLine.IsReducedSection hS.reducedSection {x | hS.reducedSection.val x = 0} :=
    eS.symm ▸ hS.isReduced_reducedSection
  have hrT : hT.reducedLine.IsReducedSection hT.reducedSection {x | hT.reducedSection.val x = 0} :=
    eT.symm ▸ hT.isReduced_reducedSection
  have hiS' : IsIrreducibleAnalyticSubset E {x | hS.reducedSection.val x = 0} := eS.symm ▸ hiS
  have hiT' : IsIrreducibleAnalyticSubset E {x | hT.reducedSection.val x = 0} := eT.symm ▸ hiT
  have hd : Disjoint {x | hS.reducedSection.val x = 0} {x | hT.reducedSection.val x = 0} := by
    rw [eS,eT]
    exact hS.disjoint_of_irreducible_bettiNumber_eq_zero hVII.1.dimension hb hT hiS hiT hne
  obtain ⟨t,ht,⟨xS,hxS,htS⟩,⟨xT,hxT,htT⟩⟩ :=
    exists_adjoint_section_nonzero_on_two hrS hrT hiS' hiT' hd hVII ha hb
  let A := ((hS.reducedLine.tensor hT.reducedLine).power (-1)).homLine (canonicalLine E X)
  have hA : A.IsTrivial := by
    refine ⟨t,?_⟩
    intro x hx
    let D := IsCompactDivisor.of_dense (dense_nonzero ht)
    obtain ⟨j,hj⟩ := D.exists_component hx
    have hneS : S ≠ j.val := by
      intro h
      apply htS
      apply j.property.1.2
      rw [← h,← eS]
      exact hxS
    have hneT : T ≠ j.val := by
      intro h
      apply htT
      apply j.property.1.2
      rw [← h,← eT]
      exact hxT
    exact hVII.not_three_irreducible_curves ha hb hS hiS hT hiT
      (D.component j) j.property.1.1 hne hneS hneT
  let B := (canonicalLine E X).tensor (hS.reducedLine.tensor hT.reducedLine)
  have hpic : A.picardClass = B.picardClass := by
    simp only [A,B,homLine,picardClass_tensor,picardClass_power,zpow_neg_one,
      mul_inv_rev,inv_inv]
    ac_rfl
  obtain ⟨e⟩ := (picardClass_eq_iff A B).mp hpic
  exact e.isTrivial_iff.mp hA

end ComplexGeometry
