module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurvePairSection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.LineBundle.Picard.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar

/-!
# Excluding three disjoint curves
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle
open CategoryTheory Opposite
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι κ μ : Type*} {F₁ : LineCocycle E X ι} {F₂ : LineCocycle E X κ}
  {F₃ : LineCocycle E X μ} {s₁ : F₁.sections} {s₂ : F₂.sections} {s₃ : F₃.sections}

/-- Three pairwise disjoint reduced irreducible curves cannot occur. -/
theorem not_three_disjoint_curves_of_classVII
    (hr₁ : F₁.IsReducedSection s₁ {x | s₁.val x = 0})
    (hr₂ : F₂.IsReducedSection s₂ {x | s₂.val x = 0})
    (hr₃ : F₃.IsReducedSection s₃ {x | s₃.val x = 0})
    (hi₁ : IsIrreducibleAnalyticSubset E {x | s₁.val x = 0})
    (hi₂ : IsIrreducibleAnalyticSubset E {x | s₂.val x = 0})
    (hi₃ : IsIrreducibleAnalyticSubset E {x | s₃.val x = 0})
    (hd₁₂ : Disjoint {x | s₁.val x = 0} {x | s₂.val x = 0})
    (hd₁₃ : Disjoint {x | s₁.val x = 0} {x | s₃.val x = 0})
    (hd₂₃ : Disjoint {x | s₂.val x = 0} {x | s₃.val x = 0})
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) : False := by
  let K := canonicalLine E X
  let A₁₂ := ((F₁.tensor F₂).power (-1)).homLine K
  let A₁₃ := ((F₁.tensor F₃).power (-1)).homLine K
  obtain ⟨t₁₂, ht₁₂, _, x, hx, htx⟩ :=
    exists_adjoint_section_nonzero_on_two hr₁ hr₂ hi₁ hi₂ hd₁₂ hVII ha hb
  obtain ⟨t₁₃, ht₁₃, _, _⟩ :=
    exists_adjoint_section_nonzero_on_two hr₁ hr₃ hi₁ hi₃ hd₁₃ hVII ha hb
  have hs₂ : s₂ ≠ 0 := by
    obtain ⟨y,hy⟩ := hr₂.dense_nonzero.nonempty
    intro h; exact hy (congrFun (congrArg Subtype.val h) y)
  have hs₃ : s₃ ≠ 0 := by
    obtain ⟨y,hy⟩ := hr₃.dense_nonzero.nonempty
    intro h; exact hy (congrFun (congrArg Subtype.val h) y)
  let V := A₁₂.tensor F₃
  let W := A₁₃.tensor F₂
  have he : W.picardClass = V.picardClass := by
    simp only [V,W,A₁₂,A₁₃,homLine,picardClass_tensor,picardClass_power,zpow_neg_one,
      mul_inv_rev,inv_inv]
    ac_rfl
  obtain ⟨e⟩ := (picardClass_eq_iff W V).mp he
  let v : V.sections := A₁₂.tensorSections F₃ t₁₂ s₃
  let w : W.sections := A₁₃.tensorSections F₂ t₁₃ s₂
  have hw : e.sectionsEquivComplex w ≠ 0 := by
    apply (map_ne_zero_iff _ e.sectionsEquivComplex.injective).mpr
    exact tensorSections_ne_zero ht₁₃ hs₂
  obtain ⟨c,hc⟩ := exists_smul_of_algebraicDimension_zero ha hw v
  have hval := congrFun (congrArg Subtype.val hc) x
  have hs₃x : s₃.val x ≠ 0 := fun h ↦ Set.disjoint_left.mp hd₂₃ hx h
  have hleft : (e.sectionsEquivComplex w).val x = 0 := by
    change (e.sectionsEquiv w).val x = 0
    rw [Iso.sectionsEquiv_apply]
    simp [w, tensorSections_apply, hx]
  have hright : v.val x ≠ 0 := by
    change t₁₂.val x * s₃.val x ≠ 0
    exact mul_ne_zero htx hs₃x
  apply hright
  change c * (e.sectionsEquivComplex w).val x = v.val x at hval
  rw [hleft, mul_zero] at hval
  exact hval.symm

end ComplexGeometry.LineCocycle
