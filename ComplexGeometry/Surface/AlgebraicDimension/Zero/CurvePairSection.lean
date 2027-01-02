module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurvePairCohomology
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurveRestriction
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Adjoint sections for disjoint curves
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle
open CategoryTheory Opposite
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι κ : Type*} {F₁ : LineCocycle E X ι} {F₂ : LineCocycle E X κ}
  {s₁ : F₁.sections} {s₂ : F₂.sections}

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- A nonzero section cannot vanish along a reduced divisor if its quotient has no sections. -/
theorem IsReducedSection.exists_nonzero_value_of_quotient_subsingleton
    {μ : Type*} {K : LineCocycle E X μ} {t : K.sections} {S : Set X}
    (hr : F₁.IsReducedSection s₁ S) (hz : Subsingleton (F₁.homLine K).sections)
    (ht : t ≠ 0) : ∃ x ∈ S, t.val x ≠ 0 := by
  by_contra! hn
  obtain ⟨u,hu⟩ := hr.dividesSection_iff.mpr hn
  have h0 : u = 0 := hz.elim _ _
  apply ht
  rw [← hu,h0]
  apply Subtype.ext
  funext x
  simp

/-- The adjoint of the sum of two disjoint curves has a nonzero section which does not vanish identically on either curve. -/
theorem exists_adjoint_section_nonzero_on_two
    (hr₁ : F₁.IsReducedSection s₁ {x | s₁.val x = 0})
    (hr₂ : F₂.IsReducedSection s₂ {x | s₂.val x = 0})
    (hi₁ : IsIrreducibleAnalyticSubset E {x | s₁.val x = 0})
    (hi₂ : IsIrreducibleAnalyticSubset E {x | s₂.val x = 0})
    (hd : Disjoint {x | s₁.val x = 0} {x | s₂.val x = 0})
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) :
    ∃ t : (((F₁.tensor F₂).power (-1)).homLine (canonicalLine E X)).sections,
      t ≠ 0 ∧ (∃ x, s₁.val x = 0 ∧ t.val x ≠ 0) ∧
        (∃ x, s₂.val x = 0 ∧ t.val x ≠ 0) := by
  let K := canonicalLine E X
  let A := ((F₁.tensor F₂).power (-1)).homLine K
  let B := (F₂.homLine (F₁.power (-1))).homLine K
  have he : B.picardClass = A.picardClass := by
    simp only [A,B,homLine,picardClass_tensor,picardClass_power,zpow_neg_one,
      mul_inv_rev,inv_inv]
  obtain ⟨e⟩ := (picardClass_eq_iff B A).mp he
  have hrank : finrank ℂ A.sections = 1 := by
    rw [← e.sectionsEquivComplex.finrank_eq]
    exact finrank_two_adjoint_of_classVII hr₁ hr₂ hi₁ hi₂ hd hVII ha hb
  let : FiniteDimensional ℂ A.sections := A.finiteDimensional_sections
  let : Nontrivial A.sections := finrank_pos_iff.mp (by omega : 0 < finrank ℂ A.sections)
  obtain ⟨t,ht⟩ := exists_ne (0 : A.sections)
  have ht1 : Subsingleton (F₁.homLine A).sections := by
    have hpic : (F₁.homLine A).picardClass = ((F₂.power (-1)).homLine K).picardClass := by
      simp only [A,homLine,picardClass_tensor,picardClass_power,zpow_neg_one,
        mul_inv_rev,inv_inv]
      simp [mul_comm, mul_left_comm]
    obtain ⟨u⟩ := (picardClass_eq_iff _ _).mp hpic
    have hh := (hr₂.restriction_and_adjoint_of_classVII hi₂ hVII ha hb).2.2
    exact u.sectionsEquivComplex.symm.surjective.subsingleton
  have ht2 : Subsingleton (F₂.homLine A).sections := by
    have hpic : (F₂.homLine A).picardClass = ((F₁.power (-1)).homLine K).picardClass := by
      simp only [A,homLine,picardClass_tensor,picardClass_power,zpow_neg_one,
        mul_inv_rev,inv_inv]
      simp [mul_assoc, mul_comm]
    obtain ⟨u⟩ := (picardClass_eq_iff _ _).mp hpic
    have hh := (hr₁.restriction_and_adjoint_of_classVII hi₁ hVII ha hb).2.2
    exact u.sectionsEquivComplex.symm.surjective.subsingleton
  exact ⟨t,ht,hr₁.exists_nonzero_value_of_quotient_subsingleton ht1 ht,
    hr₂.exists_nonzero_value_of_quotient_subsingleton ht2 ht⟩

end ComplexGeometry.LineCocycle
