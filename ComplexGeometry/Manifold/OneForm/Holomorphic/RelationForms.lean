module

import ComplexGeometry.Manifold.OneForm.Holomorphic.ConstantDifferences
import ComplexGeometry.Sheaf.Period.Rational.RelationPrimitives
import ComplexGeometry.Sheaf.Period.Rational.RelationCoefficients
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodDifferential
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-!
# Independent holomorphic differentials from arbitrary relations among integral periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module

variable {I J : Type} [Fintype I] [Fintype J] {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X]

omit [Fintype I] in
private theorem independent_of_relation_primitives
    {U : X → Opens X} {g : X → X → J → ℂ} {α : J → holomorphicOneForms E X}
    (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x)
    (ha : ∀ i j x, x ∈ U i → (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x)
    (w : J → I → ℂ) (hw : LinearIndependent ℂ w)
    (ht : ∀ f : (J → ℂ) →+ ℝ, (∀ a y, y ∈ U a →
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun v ↦ (f (g a v) : ℂ)) y) →
      ∀ i, f (fun j ↦ w j i) = 0) : LinearIndependent ℂ α := by
  classical
  refine (Fintype.linearIndependent_iff (R := ℂ) (v := α)).mpr ?_
  intro c hc
  let l : (J → ℂ) →ₗ[ℂ] ℂ := ∑ j, c j • LinearMap.proj j
  have he (z : J → ℂ) : l z = ∑ j, c j * z j := by simp [l]
  have htest (r : ℂ →ₗ[ℝ] ℝ) (i : I) : r (l (fun j ↦ w j i)) = 0 := by
    let f := (r.comp (l.restrictScalars ℝ)).toAddMonoidHom
    refine ht f ?_ i
    intro a y hy
    apply (contMDiffAt_const (c := (r (l (g a y)) : ℂ))).congr_of_eventuallyEq
    filter_upwards [locallyConstant_of_period_relation hg ha c hc hy] with v hv
    change (r (l (g a v)) : ℂ) = (r (l (g a y)) : ℂ)
    rw [he,he]
    exact congrArg (fun z ↦ (r z : ℂ)) hv
  refine (Fintype.linearIndependent_iff (R := ℂ) (v := w)).mp hw c ?_
  funext i
  have hz : l (fun j ↦ w j i) = 0 := by
    apply Complex.ext
    · exact htest Complex.reLm i
    · exact htest Complex.imLm i
  simpa [he,Finset.sum_apply] using hz

/-- Complex relations give independent global differentials with local
holomorphic primitives. No discreteness of the projected periods is used. -/
theorem exists_independent_oneForms_of_period_relations
    (x : I → Hs (GX (TopCat.of X) ℤ) 1)
    (hx : LinearIndependent ℝ fun i ↦ integralHolomorphicClass E X 1 (x i))
    (w : J → I → ℂ) (hw : LinearIndependent ℂ w)
    (h : ∀ j, (∑ i, w j i • integralHolomorphicClass E X 1 (x i)) = 0) :
    ∃ α : J → holomorphicOneForms E X, LinearIndependent ℂ α := by
  classical
  let k := fun j ↦ periodWeights (w j)
  obtain ⟨U,g,hU,hg,hl,ht⟩ :=
    exists_primitives_of_constantHolomorphicClass_eq_zero (E := E)
      (integralTupleClass x) k (fun j ↦ vanishing_periodWeights (E := E) (w := w j) x (h j))
  obtain ⟨α,ha⟩ := exists_differential_of_constant_differences (g := g) hU hg hl
  refine ⟨α,independent_of_relation_primitives (g := g) hg ha w hw ?_⟩
  intro f hf
  have he := ht (Complex.ofRealHom.toAddMonoidHom.comp f) hf
  exact annihilate_periodWeights x hx w f he

end ComplexGeometry
